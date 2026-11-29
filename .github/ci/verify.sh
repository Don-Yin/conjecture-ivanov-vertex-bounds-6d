#!/usr/bin/env bash
# Rebuild one checkout of this repository on a fresh Linux machine and recheck it:
# pinned Lean and Mathlib, every module compiled here, the committed axiom report
# reproduced, every module replayed through the kernel, then the checks without Lean.
# A tree declared to hold the downstream package bridge/ has that package rebuilt and
# rechecked from its own files in the same way.
#   EXPECT_SHA=<commit> EXPECT_BRIDGE=<required|absent> bash verify.sh <checkout>
set -euo pipefail
die() { echo "::error::$*" >&2; exit 1; }
subject=$(cd "$1" && pwd)
work=$(mktemp -d "${RUNNER_TEMP:-/tmp}/verify.XXXXXX")

[ "$(git -C "$subject" rev-parse HEAD)" = "${EXPECT_SHA:?}" ] || die "the checkout is not at $EXPECT_SHA"
[ -z "$(git -C "$subject" status --porcelain --ignored)" ] || die "the checkout is not pristine"
# The workflow states whether this tree holds bridge/, so that nothing is skipped silently.
case ${EXPECT_BRIDGE:?} in
  required) [ -f "$subject/bridge/lakefile.toml" ] || die "bridge/ is missing from the checkout" ;;
  absent) [ ! -e "$subject/bridge" ] || die "the checkout holds bridge/, which this run would not check" ;;
  *) die "EXPECT_BRIDGE is neither required nor absent" ;;
esac

# The run writes about 12 GiB. Only GitHub's own disposable Ubuntu image may make room,
# by deleting two preinstalled SDKs it never uses; any other machine stops here.
need=13000
free() { df -Pm "$work" | awk 'NR == 2 { print $4 }'; }
if [ "$(free)" -lt "$need" ]; then
  if [ "${GITHUB_ACTIONS:-}" = true ] && [ "${RUNNER_OS:-}" = Linux ] \
    && [ "${RUNNER_ENVIRONMENT:-}" = github-hosted ] && grep -qx 'ID=ubuntu' /etc/os-release; then
    sudo rm -rf /usr/local/lib/android /usr/share/dotnet
  fi
  [ "$(free)" -ge "$need" ] || die "$need MiB of free disk are needed, $(free) MiB are available"
fi

# Lean, from the release archive pinned by SHA-256.
case $(uname -m) in
  x86_64) archive=lean-4.33.1-linux sum=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235 ;;
  aarch64) archive=lean-4.33.1-linux_aarch64 sum=f7353a8b2a8741c84558523e450556f9a1c45e3cafcf54399ce68c6a24c55f07 ;;
  *) die "no pinned Lean archive for $(uname -m)" ;;
esac
[ "$(cat "$subject/lean/lean-toolchain")" = leanprover/lean4:v4.33.1 ] || die "lean/lean-toolchain is not Lean 4.33.1"
curl -fsSL --retry 5 --retry-all-errors -o "$work/lean.tar.zst" \
  "https://github.com/leanprover/lean4/releases/download/v4.33.1/$archive.tar.zst"
echo "$sum  $work/lean.tar.zst" | sha256sum -c -
mkdir "$work/lean"
tar --zstd -xf "$work/lean.tar.zst" -C "$work/lean" --strip-components=1
rm "$work/lean.tar.zst"
export PATH="$work/lean/bin:$PATH"
lean --version

# Mathlib and its dependencies at the commits fixed by the manifest. Their compiled
# files come from the public Mathlib cache, and none may be left to build.
cd "$subject/lean"
echo "afe522ae2d53570628e2dc93ed8964102b47d4716aa94b14a64001fcbdce5ff6  lake-manifest.json" | sha256sum -c -
lake exe cache get
lake build --no-build Mathlib

# Every tracked module is compiled in this run, and nothing else is.
git ls-files '*.lean' | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > "$work/modules"
LEAN_NUM_THREADS=1 lake build 2>&1 | tee "$work/build.log"
sed -nE 's#^[^ ]+ \[[0-9]+/[0-9]+\] Built ([^ ]+).*#\1#p' "$work/build.log" | LC_ALL=C sort > "$work/built"
diff "$work/modules" "$work/built" || die "the modules compiled here are not exactly the tracked sources"

# The fresh axiom report is the committed one and names only the three standard axioms.
LEAN_NUM_THREADS=1 lake env lean Primitive6D.lean > "$work/axioms.log"
diff ../docs/verification/axioms.log "$work/axioms.log" || die "the axiom report differs from docs/verification/axioms.log"
standard='(propext|Classical\.choice|Quot\.sound)'
if tr -s '\n ' ' ' < "$work/axioms.log" | grep -oE 'axioms: \[[^]]*\]' | grep -vxE "axioms: \[$standard(, $standard)*\]"; then
  die "the axiom report names an axiom other than propext, Classical.choice, Quot.sound"
fi

# The kernel accepts every module again. v1.0.0 has no committed replay log to compare.
# shellcheck disable=SC2046
LEAN_NUM_THREADS=1 lake env leanchecker -v $(cut -d. -f1 "$work/modules" | LC_ALL=C sort -u) > "$work/kernel.log"
sed 's/^replaying //' "$work/kernel.log" | LC_ALL=C sort > "$work/replayed"
diff "$work/modules" "$work/replayed" || die "the kernel replay did not cover exactly the tracked sources"

# The downstream package, added in v1.1.0: the files of bridge/ in this checkout, compiled
# against Primitive6D and IvanovVertices at the two commits fixed by its manifest.
if [ "$EXPECT_BRIDGE" = required ]; then
  cd "$subject/bridge"
  [ "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1 ] || die "bridge/lean-toolchain is not Lean 4.33.1"
  echo "a0480e2bfc036451524923f56a758e01dbee9b2cc6749fde13f7ec2365620c5a  lake-manifest.json" | sha256sum -c -
  # Mathlib and its dependencies are the directories just checked for lean/, moved here
  # instead of being downloaded twice, so lean/ cannot be built again below this line.
  # Lake clones only the two libraries, and every package must sit at its manifest commit.
  mkdir .lake
  mv ../lean/.lake/packages .lake/packages
  lake build --no-build Mathlib
  python3 -c 'import json
for p in json.load(open("lake-manifest.json"))["packages"]: print(p["name"], p["rev"])' > "$work/pins"
  while read -r name rev; do
    [ "$(git -C ".lake/packages/$name" rev-parse HEAD)" = "$rev" ] || die "bridge/.lake/packages/$name is not at $rev"
  done < "$work/pins"
  # The Primitive6D fetched at its commit is the library of this checkout, file for file.
  # After a change under lean/, move the pin to the commit that carries the change.
  sums() { (cd "$1" && git ls-files -z 'lean/*.lean' | xargs -0 sha256sum); }
  sums "$subject" > "$work/lean-here"
  sums .lake/packages/primitive6d > "$work/lean-pinned"
  diff "$work/lean-here" "$work/lean-pinned" || die "the Primitive6D pinned by bridge/ is not the library under lean/"

  # No construct that bypasses the kernel or adds an assumption. The scan passes only
  # with grep status 1: every source was read and no line was selected.
  scan=0
  # shellcheck disable=SC2046
  grep -nEw 'sorry|admit|native_decide|axiom|unsafe|opaque|partial|implemented_by|extern|reduceBool|ofReduceBool' \
    $(git ls-files '*.lean') || scan=$?
  [ "$scan" -eq 1 ] || die "the source scan of bridge/ selected a line or failed (grep status $scan)"

  # Every tracked module of bridge/ and every module of the two libraries is compiled in
  # this run, and nothing else is.
  { git ls-files '*.lean' | grep -v '^checks/'
    for package in primitive6d ivanovvertices; do
      git -C ".lake/packages/$package" ls-files 'lean/*.lean' | sed 's|^lean/||'
    done
  } | sed 's/\.lean$//; s|/|.|g' | LC_ALL=C sort > "$work/bridge-modules"
  LEAN_NUM_THREADS=1 lake build 2>&1 | tee "$work/bridge-build.log"
  sed -nE 's#^[^ ]+ \[[0-9]+/[0-9]+\] Built ([^ ]+).*#\1#p' "$work/bridge-build.log" | LC_ALL=C sort > "$work/bridge-built"
  diff "$work/bridge-modules" "$work/bridge-built" \
    || die "the modules compiled for bridge/ are not exactly its tracked sources and the two pinned libraries"

  # The two sharp theorems have the types written out in checks/statements.lean, and every
  # declaration of the bridge rests on the three standard axioms only. Both reports are
  # the committed ones.
  for check in statements all-axioms; do
    LEAN_NUM_THREADS=1 lake env lean "checks/$check.lean" > "$work/$check.log"
    diff "../docs/verification/bridge/$check.log" "$work/$check.log" \
      || die "the report of bridge/checks/$check.lean differs from docs/verification/bridge/$check.log"
  done
  for theorem in sixNoncube_isGreatest sixTenFacets_isGreatest; do
    grep -qxF "'IvanovSixBridge.$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/statements.log" \
      || die "bridge/checks/statements.lean does not report $theorem on the three standard axioms"
  done
  if tr -s '\n ' ' ' < "$work/statements.log" | grep -oE 'axioms: \[[^]]*\]' | grep -vxE "axioms: \[$standard(, $standard)*\]"; then
    die "bridge/checks/statements.lean names an axiom other than propext, Classical.choice, Quot.sound"
  fi
  grep -qxE "total: [1-9][0-9]* declarations; principles used: \[$standard(, $standard)*\]" "$work/all-axioms.log" \
    || die "bridge/checks/all-axioms.lean does not total its declarations on the three standard axioms"

  # The kernel accepts every module of the bridge and of the two libraries again.
  # shellcheck disable=SC2046
  LEAN_NUM_THREADS=1 lake env leanchecker -v $(cut -d. -f1 "$work/bridge-modules" | LC_ALL=C sort -u) > "$work/bridge-kernel.log"
  sed 's/^replaying //' "$work/bridge-kernel.log" | LC_ALL=C sort > "$work/bridge-replayed"
  diff "$work/bridge-modules" "$work/bridge-replayed" \
    || die "the kernel replay for bridge/ did not cover exactly its sources and the two pinned libraries"
  sed 's/^replaying //' ../docs/verification/bridge/kernel-replay.log | LC_ALL=C sort | diff - "$work/bridge-replayed" \
    || die "the replayed modules differ from docs/verification/bridge/kernel-replay.log"
fi

# Checks that do not use Lean.
cd "$subject"
# Both witnesses and both counting tables, regenerated in exact rational arithmetic.
PYTHONDONTWRITEBYTECODE=1 python3 scripts/regenerate.py "$work/generated"
diff -r "$work/generated" certificates || die "the regenerated files differ from certificates/"
grep -E '^[0-9a-f]{64}  ' docs/verification/regeneration.log | sha256sum -c -
# Added in v1.1.0: every vertex and the rank of every facet of the three examples of
# bridge/, in integer arithmetic.
if [ "$EXPECT_BRIDGE" = required ]; then
  node bridge/checks/facet-rank.mjs | cmp - docs/verification/bridge/facet-rank.json
fi

[ -z "$(git -C "$subject" status --porcelain)" ] || die "the run changed tracked files"
echo "verified $EXPECT_SHA"
