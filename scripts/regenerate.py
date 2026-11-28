"""Exact checks of the ten- and eleven-facet sharp witnesses and 211 one-spare patterns."""

import csv
import json
import logging
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

log = logging.getLogger(__name__)
K = 5


def upper_bound(d: int, n: int) -> int:
    """Evaluate equation (3) exactly for n facets of a d-polytope."""
    return sum(comb(n - (d + j) // 2, n - d) for j in (1, 2))


def active_vertices(a: list[Fraction], b: list[int]) -> set[tuple[Fraction, ...]]:
    """Enumerate all 462 six-hyperplane intersections; reject deficient or infeasible ones."""
    points = set()
    for indices in combinations(range(2 * K + 1), K + 1):
        active = set(indices)
        rows = [(2*i in active, 2*i+1 in active) for i in range(K)]
        if not all(lo or hi for lo, hi in rows):
            continue  # unpinned x_i makes the matrix singular
        if 2*K in active:
            t = Fraction(0)
        else:
            j = next(i for i, (lo, hi) in enumerate(rows) if lo and hi)
            if a[j] == 0:
                continue
            t = b[j] / a[j]
        widths = [c - w*t for c, w in zip(b, a, strict=True)]
        if t >= 0 and min(widths) >= 0:
            points.add((t, *(Fraction(0) if lo else widths[i] for i, (lo, _) in enumerate(rows))))
    return points


def eleven_rows(a: list[Fraction], b: list[int]) -> list:
    """Build the one-spare inequalities in t,x0,…,x4 coordinates."""
    rows = []
    for i in range(K):
        unit = [Fraction(j == i) for j in range(K)]
        rows.extend([([0, *(-x for x in unit)], 0), ([a[i], *unit], b[i])])
    rows.append(([-1] + [0]*K, 0))
    return rows


def solve_rows(rows: list) -> set[tuple[Fraction, ...]]:
    """Intersect all six-row subsystems by rational elimination; test every original inequality."""
    dim = len(rows[0][0])
    pts = set()
    for sub in combinations(rows, dim):
        m = [list(map(Fraction, (*r, c))) for r, c in sub]
        for j in range(dim):
            p = next((k for k in range(j, dim) if m[k][j]), None)
            if p is None:
                break
            m[j], m[p] = m[p], m[j]
            m[j] = [x / m[j][j] for x in m[j]]
            for k in range(dim):
                if k != j:
                    m[k] = [x - m[k][j]*y for x, y in zip(m[k], m[j], strict=True)]
        else:
            v = tuple(r[-1] for r in m)
            if all(sum(x*y for x, y in zip(r, v, strict=True)) <= c for r, c in rows):
                pts.add(v)
    return pts


def ten_witness(certs: Path) -> None:
    """Cross-check the 44 integral points against all 210 six-row choices from ten facets."""
    caps = [10, 11, 13, 16]
    rows = [([-int(i == j) for j in range(6)], 0) for i in range(6)]
    rows += [([i+1, 1, *(int(i == j) for j in range(4))], cap) for i, cap in enumerate(caps)]
    pts = solve_rows(rows)
    base = [(0, 0), (0, 10), (1, 9), (2, 7), (3, 4), (4, 0)]
    predicted = {(t, u, *((caps[i] - (i+1)*t - u) if mask >> i & 1 else 0 for i in range(4)))
                 for t, u in base for mask in range(16)}
    if pts != predicted or len(pts) != 44:
        raise ValueError(f'ten facets: predicted={len(predicted)}, solved={len(pts)}, difference={pts ^ predicted}')
    cert = {'coordinates': ['t', 'u', 'x0', 'x1', 'x2', 'x3'], 'rows_le': rows,
            'six_row_choices': comb(10, 6), 'base': base, 'count': len(pts),
            'vertices': [list(map(str, p)) for p in sorted(pts)]}
    (certs / 'ten-sharp.json').write_text(json.dumps(cert, indent=2) + '\n')
    log.info('ten-facet witness: %d distinct vertices from %d six-row choices', len(pts), comb(10, 6))


def run(results: Path) -> None:
    """Enumerate representatives and write the complete pattern table and one sharp witness."""
    results.mkdir(parents=True, exist_ok=True)
    tables = certs = results
    ten_witness(certs)
    log.info('evaluating cyclic bounds and 211 labelled rational patterns under %s', results)
    with (tables / 'cyclic-bounds.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['dimension', 'facets', 'upper_bound_theorem', 'maximal_positive_basis_is_cube'])
        for d in range(4, 7):
            for n in range(d+1, 2*d+1):
                w.writerow([d, n, upper_bound(d, n), n == 2*d])
    histogram = {}
    with (tables / 'patterns.csv').open('w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['support_mask', 'collapse_mask', 'collapse_count', 'vertices'])
        for s in range(1, 1 << K):
            a = [Fraction((s >> i) & 1, s.bit_count()) for i in range(K)]
            for d in range(1, 1 << K):
                if d & ~s:
                    continue
                b = [1 if d & (1 << i) else 2 for i in range(K)]
                pts = active_vertices(a, b)
                expected = 2**K + 2**(K - d.bit_count())
                if len(pts) != expected:
                    raise ValueError(f's={s}, d={d}, observed={len(pts)}, expected={expected}')
                w.writerow([s, d, d.bit_count(), len(pts)])
                histogram[len(pts)] = histogram.get(len(pts), 0) + 1
                if s == d == 1:
                    if solve_rows(eleven_rows(a, b)) != pts:
                        raise ValueError('independent rational enumeration disagrees at s=d=1')
                    witness = {'coordinates': ['t', *(f'x{i}' for i in range(K))],
                               'a': list(map(str, a)), 'b': b, 'count': len(pts),
                               'vertices': [list(map(str, v)) for v in sorted(pts)]}
                    (certs / 'sharp-example.json').write_text(json.dumps(witness, indent=2) + '\n')
    if sum(histogram.values()) != 211 or max(histogram) != 48:
        raise ValueError(f'unexpected pattern histogram {histogram}')
    log.info('labelled pattern counts by vertex count: %s', sorted(histogram.items()))


if __name__ == '__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='directory for the four generated files')
    logging.basicConfig(level=logging.INFO, format='%(message)s')
    run(parser.parse_args().output)
