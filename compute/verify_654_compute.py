#!/usr/bin/env python3
"""Exact finite checks for the Erdős–Pach variant of problem 654.

Compare the two-axis construction, Eisenstein configurations and one-step
bisector witnesses. Check eight symbolic identities and enumerate all
orientations of the Fano plane over the sixth cyclotomic field. Decimal
ratios and logarithms are for display only. No extrapolation in dimension
or number of points is certified.
"""

import argparse
import hashlib
import json
import math
import os
import sys
from fractions import Fraction

VIOLATION_EXIT = 10


class VerificationViolation(Exception):
    """Raised when an exact mathematical verification check fails."""


def require(cond: bool, label: str, detail: str = "") -> None:
    if not cond:
        msg = f"{label}: {detail}" if detail else label
        raise VerificationViolation(msg)


# ---------------------------------------------------------------------------
# Exact Eisenstein integer arithmetic in Z[zeta], zeta = (1 + i*sqrt(3))/2
# Represent a = u + v*zeta as (u, v) in Z^2.
# zeta^2 = zeta - 1, N(u + v*zeta) = u^2 + u*v + v^2 in Z.
# Collinearity: det([u_i, v_i, 1]) == 0.
# Concyclicity: det([u_i, v_i, u_i^2 + u_i*v_i + v_i^2, 1]) == 0.
# ---------------------------------------------------------------------------
def z_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def z_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def z_mul(a, b):
    u1, v1 = a
    u2, v2 = b
    return (u1 * u2 - v1 * v2, u1 * v2 + v1 * u2 + v1 * v2)


def z_eq_plus(a, b):
    du = b[0] - a[0]
    dv = b[1] - a[1]
    return (a[0] - dv, a[1] + du + dv)


def build_minkowski_z(cs, base):
    pts = [(0, 0)]
    for c in cs:
        pts = [z_add(p, z_mul(c, b)) for p in pts for b in base]
    return pts


def evaluate_exact_lattice(pts, is_eisenstein=True):
    """
    Exact integer evaluation of NoThreeCollinear, NoFourConcyclic, AtMostTwoPerCircle,
    T(A), min_t, max_t, L1, L2, L3+, equilateral count, and M_+(A).
    """
    n = len(pts)
    require(len(set(pts)) == n, "distinct_points", f"duplicate points in set of size {n}")

    us = [p[0] for p in pts]
    vs = [p[1] for p in pts]
    if is_eisenstein:
        ns = [u * u + u * v + v * v for u, v in pts]
    else:
        ns = [u * u + v * v for u, v in pts]

    # Distance matrix
    D = [[0] * n for _ in range(n)]
    for i in range(n):
        ui, vi = us[i], vs[i]
        Di = D[i]
        for j in range(i + 1, n):
            du = ui - us[j]
            dv = vi - vs[j]
            d = (du * du + du * dv + dv * dv) if is_eisenstein else (du * du + dv * dv)
            Di[j] = d
            D[j][i] = d

    # Per-vertex distance multiplicities, T(A), min_t, max_t, max_d, maxC
    T = 0
    min_t = 10**9
    max_t = 0
    max_d = 0
    max_c = 0
    fibers = []
    for i in range(n):
        by_d = {}
        Di = D[i]
        for j in range(n):
            if j == i:
                continue
            d = Di[j]
            if d in by_d:
                by_d[d].append(j)
            else:
                by_d[d] = [j]
        dist_cnt = len(by_d)
        if dist_cnt > max_d:
            max_d = dist_cnt
        t_i = 0
        fib_i = []
        for ys in by_d.values():
            c = len(ys)
            if c > max_c:
                max_c = c
            t_i += c * (c - 1) // 2
            if c == 2:
                fib_i.append((ys[0], ys[1]))
        if all(len(group) <= 2 for group in by_d.values()):
            require(dist_cnt + t_i + 1 == n, "pin_deficit", f"pin {i}")
        fibers.append(fib_i)
        T += t_i
        if t_i < min_t:
            min_t = t_i
        if t_i > max_t:
            max_t = t_i

    # L1, L2, L3+ and equilateral triangles
    L1 = 0
    L2 = 0
    L3p = 0
    eq = 0
    for y in range(n):
        Dy = D[y]
        for z in range(y + 1, n):
            Dz = D[z]
            dyz = Dy[z]
            ap = 0
            for x in range(n):
                if x == y or x == z:
                    continue
                if Dy[x] == Dz[x]:
                    ap += 1
                    if x > z and Dy[x] == dyz:
                        eq += 1
            if ap == 1:
                L1 += 1
            elif ap == 2:
                L2 += 1
            elif ap >= 3:
                L3p += 1

    # Exact NoThreeCollinear count
    col3 = 0
    for i in range(n):
        ui, vi = us[i], vs[i]
        for j in range(i + 1, n):
            dx1 = us[j] - ui
            dy1 = vs[j] - vi
            for k in range(j + 1, n):
                if dx1 * (vs[k] - vi) == dy1 * (us[k] - ui):
                    col3 += 1

    # Exact NoFourConcyclic count via shifted 3x3 paraboloid determinant
    conc4 = 0
    for i in range(n - 3):
        ui, vi, ni = us[i], vs[i], ns[i]
        xs = [us[m] - ui for m in range(i + 1, n)]
        ys = [vs[m] - vi for m in range(i + 1, n)]
        zs = [ns[m] - ni for m in range(i + 1, n)]
        L = len(xs)
        for j in range(L - 2):
            xj, yj, zj = xs[j], ys[j], zs[j]
            for k in range(j + 1, L - 1):
                xk, yk, zk = xs[k], ys[k], zs[k]
                nx = yj * zk - zj * yk
                ny = zj * xk - xj * zk
                nz = xj * yk - yj * xk
                if nz == 0:
                    continue
                for l in range(k + 1, L):
                    if nx * xs[l] + ny * ys[l] + nz * zs[l] == 0:
                        conc4 += 1

    # M_+ count for Eisenstein sets
    M_plus = 0
    if is_eisenstein:
        pset = set(pts)
        for a in pts:
            for b in pts:
                if z_eq_plus(a, b) in pset:
                    M_plus += 1

    return {
        "n": n,
        "T": T,
        "min_t": min_t,
        "max_t": max_t,
        "max_d": max_d,
        "L1": L1,
        "L2": L2,
        "L3plus": L3p,
        "eq": eq,
        "col3": col3,
        "conc4": conc4,
        "maxC": max_c,
        "M_plus": M_plus,
        "fibers": fibers,
    }


def check_valid_point_set(
    pts,
    name,
    expected_n,
    min_T,
    min_min_t,
    max_allowed_c,
    require_general_position=True,
    is_eisenstein=True,
):
    stats = evaluate_exact_lattice(pts, is_eisenstein=is_eisenstein)
    require(stats["n"] == expected_n, f"{name}_size", f"got {stats['n']}, expected {expected_n}")
    if require_general_position:
        require(stats["col3"] == 0, f"{name}_no_three_collinear", f"col3={stats['col3']}")
    require(stats["conc4"] == 0, f"{name}_no_four_concyclic", f"conc4={stats['conc4']}")

    require(
        stats["maxC"] <= max_allowed_c,
        f"{name}_circle_multiplicity",
        f"maxC={stats['maxC']} > {max_allowed_c}",
    )
    require(stats["T"] >= min_T, f"{name}_T_lower_bound", f"T={stats['T']} < {min_T}")
    require(
        stats["min_t"] >= min_min_t,
        f"{name}_min_t_lower_bound",
        f"min_t={stats['min_t']} < {min_min_t}",
    )
    if max_allowed_c == 2:
        # Exact deficit identity: sum d(x) = n(n-1) - T(A) and max_d == (n-1) - min_t
        require(
            stats["max_d"] == expected_n - 1 - stats["min_t"],
            f"{name}_deficit_identity",
            f"max_d={stats['max_d']} != {expected_n - 1 - stats['min_t']}",
        )
        if require_general_position:
            require(
                stats["L1"] + 2 * stats["L2"] == stats["T"] and stats["L3plus"] == 0,
                f"{name}_L1_L2_identity",
                f"L1={stats['L1']}, L2={stats['L2']}, L3+={stats['L3plus']}, T={stats['T']}",
            )
    return stats


def verify_onestep_bisector_witness(stats, witness_indices, name):
    """
    Verify that every vertex u not in S has >= 2 distinct double fibers {y, z} subset S
    (so S determines A \\ S in one simultaneous bisector-intersection step).
    """
    n = stats["n"]
    S = set(witness_indices)
    require(len(S) == len(witness_indices), f"{name}_witness_unique", "duplicate indices in S")
    require(all(0 <= i < n for i in S), f"{name}_witness_range", "index out of range")
    fibers = stats["fibers"]
    min_cov = 10**9
    for u in range(n):
        if u in S:
            continue
        cov = sum(1 for (y, z) in fibers[u] if y in S and z in S)
        if cov < min_cov:
            min_cov = cov
        require(
            cov >= 2,
            f"{name}_onestep_coverage",
            f"vertex {u} has only {cov} < 2 complete double fibers inside S",
        )
    return len(S), min_cov


# ---------------------------------------------------------------------------
# Exact Q(zeta) arithmetic for STS(7) non-realizability proof
# Element a + b*zeta represented as (Fraction(a), Fraction(b)), zeta^2 = zeta - 1.
# ---------------------------------------------------------------------------
def qz_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qz_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qz_mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def qz_inv(x):
    a, b = x
    nrm = a * a + a * b + b * b
    require(nrm != 0, "qz_zero_inv", "division by zero in Q(zeta)")
    # (a + b*z)((a + b) - b*z) = a^2 + ab + b^2
    return ((a + b) / nrm, -b / nrm)


def qz_matrix_rank(mat):
    rows = len(mat)
    cols = len(mat[0])
    A = [row[:] for row in mat]
    zero = (Fraction(0), Fraction(0))
    rank = 0
    for c in range(cols):
        piv = -1
        for r in range(rank, rows):
            if A[r][c] != zero:
                piv = r
                break
        if piv == -1:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv_p = qz_inv(A[rank][c])
        A[rank] = [qz_mul(val, inv_p) for val in A[rank]]
        for r in range(rank + 1, rows):
            if A[r][c] != zero:
                fac = A[r][c]
                A[r] = [qz_sub(A[r][j], qz_mul(fac, A[rank][j])) for j in range(cols)]
        rank += 1
    return rank


def verify_sts7_nonrealizable():
    """
    Exact check over Q(zeta) that all 2^7 = 128 orientations of STS(7) (Fano plane)
    have rank 6 on 7 variables (nullity 1 = constant vector only), proving STS(7) has
    no non-constant equilateral realization in C.
    """
    fano = [(0, 1, 3), (1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 0), (5, 6, 1), (6, 0, 2)]
    z0 = (Fraction(0), Fraction(0))
    z1 = (Fraction(1), Fraction(0))
    # omega = e^{2*pi*i/3} = zeta - 1 = (-1, 1); omega^2 = -zeta = (0, -1)
    w1 = (Fraction(-1), Fraction(1))
    w2 = (Fraction(0), Fraction(-1))
    max_nullity = 0
    for bits in range(1 << len(fano)):
        M = [[z0] * 7 for _ in range(7)]
        for r, (i, j, k) in enumerate(fano):
            if (bits >> r) & 1:
                M[r][i] = z1
                M[r][j] = w1
                M[r][k] = w2
            else:
                M[r][i] = z1
                M[r][k] = w1
                M[r][j] = w2
        rank = qz_matrix_rank(M)
        nullity = 7 - rank
        require(nullity == 1, "orientation_nullity", f"orientation {bits}")
        if nullity > max_nullity:
            max_nullity = nullity
    require(
        max_nullity == 1,
        "sts7_nonrealizable",
        f"expected max_nullity=1 over Q(zeta), got {max_nullity}",
    )
    return max_nullity


def verify_b8_symbolic_identities():
    """
    Exact symbolic check in Z[zeta][a, b] (linear forms (alpha, beta) representing alpha*a + beta*b)
    that B_8 = {+-a, +-b, +-((1-z)a + z*b), +-(z*a - (1-z)*b)} satisfies all 8 equilateral
    identities p + omega*q + omega^2*r == 0 identically for ALL a, b in C.
    """
    z0 = (0, 0)
    z1 = (1, 0)
    z = (0, 1)
    # 1 - z = (1, -1)
    omz = (1, -1)
    # omega = z - 1 = (-1, 1), omega^2 = -z = (0, -1)
    w1 = (-1, 1)
    w2 = (0, -1)

    def neg_lf(v):
        return (z_sub(z0, v[0]), z_sub(z0, v[1]))

    def scale_lf(c, v):
        return (z_mul(c, v[0]), z_mul(c, v[1]))

    def add_lf(u, v):
        return (z_add(u[0], v[0]), z_add(u[1], v[1]))

    va = (z1, z0)
    vb = (z0, z1)
    vc = (omz, z)
    vd = (z, z_sub(z0, omz))
    pts = [va, vb, vc, vd, neg_lf(va), neg_lf(vb), neg_lf(vc), neg_lf(vd)]
    # 8 equilateral triples (indices into pts):
    # 0:+a, 1:+b, 2:+c, 3:+d, 4:-a, 5:-b, 6:-c, 7:-d
    # (+a,+b,+c), (-a,-b,-c), (+a,-b,+d), (-a,+b,-d), (+a,-c,-d), (-a,+c,+d), (+b,-c,+d), (-b,+c,-d)
    triples = [
        (0, 1, 2),
        (4, 5, 6),
        (0, 5, 3),
        (4, 1, 7),
        (0, 6, 7),
        (4, 2, 3),
        (1, 6, 3),
        (5, 2, 7),
    ]
    zero_lf = (z0, z0)
    verified = 0
    for i, j, k in triples:
        s1 = add_lf(add_lf(pts[i], scale_lf(w1, pts[j])), scale_lf(w2, pts[k]))
        s2 = add_lf(add_lf(pts[i], scale_lf(w1, pts[k])), scale_lf(w2, pts[j]))
        ok = (s1 == zero_lf) or (s2 == zero_lf)
        require(ok, "b8_symbolic_identity", f"triple {(i, j, k)} failed equilateral identity")
        verified += 1
    return verified


# ---------------------------------------------------------------------------
# Reference exact configurations
# ---------------------------------------------------------------------------
B3 = [(0, 0), (1, 0), (0, 1)]
B4 = [(0, 0), (1, 0), (0, 1), (1, 1)]
B8 = [(0, 0), (1, 3), (-3, 4), (-3, 1), (-7, 2), (-5, 7), (-6, 5), (-1, -2)]
B24 = [
    (0, 0), (1, 0), (0, 1), (3, 2), (-11, 16), (-1, 5), (5, 11), (5, -3),
    (2, -4), (8, 13), (-4, 3), (-15, 5), (-3, -1), (16, -4), (-4, -11), (20, -7),
    (13, -20), (16, -18), (-7, -12), (-12, 20), (-20, 8), (-3, -15), (11, -15), (19, -3),
]
CS_A = [(1, 0), (3, 7), (19, 53)]
CS_B8_2 = [(1, 0), (103, 317)]
CS_R = [(1, 0), (11, 29), (317, 1009)]

def find_deterministic_witness_S(stats):
    """Deterministic greedy 1-step bisector witness (no randomness; verified by verifier)."""
    n = stats["n"]
    fibers = stats["fibers"]
    S = set(range(n))
    for v in range(n):
        S.remove(v)
        ok = True
        for u in range(n):
            if u in S:
                continue
            cov = 0
            for (y, z) in fibers[u]:
                if y in S and z in S:
                    cov += 1
                    if cov >= 2:
                        break
            if cov < 2:
                ok = False
                break
        if not ok:
            S.add(v)
    return sorted(S)


def build_fe26(m=10):
    pts = []
    for k in range(10, m + 10):
        pts.append((0, 3**k))
        pts.append((0, -(3**k)))
        pts.append((2**k, 0))
        pts.append((-(2**k), 0))
    return pts


def run_all_checks(write_constants_path=None):
    # 1. Fe26 exact audit (m=10, n=40)
    fe26_pts = build_fe26(10)
    fe26_s = check_valid_point_set(
        fe26_pts,
        "fe26_m10",
        expected_n=40,
        min_T=400,
        min_min_t=10,
        max_allowed_c=2,
        require_general_position=False,
        is_eisenstein=False,
    )
    require(fe26_s["col3"] == 2280, "fe26_collinear_count", f"col3={fe26_s['col3']} != 2280")
    require(fe26_s["L3plus"] == 20, "fe26_rich_bisectors", f"L3plus={fe26_s['L3plus']} != 20")
    require(fe26_s["max_d"] == 29, "fe26_max_d", f"max_d={fe26_s['max_d']} != 29")

    # 2. Symbolic B8 identity check
    b8_sym = verify_b8_symbolic_identities()

    # 3. Exact B8 family checks (maxC = 2)
    s_b8 = check_valid_point_set(B8, "B8", 8, 24, 3, 2, True, True)
    require(s_b8["L2"] == 0 and s_b8["eq"] == 8 and s_b8["M_plus"] == 32, "B8_exact_counts")

    b8_x_b3 = [z_add(a, z_mul((103, 317), b)) for a in B8 for b in B3]
    s_b8x3 = check_valid_point_set(b8_x_b3, "B8xB3", 24, 168, 7, 2, True, True)
    require(s_b8x3["L2"] == 0 and s_b8x3["eq"] == 56 and s_b8x3["M_plus"] == 192, "B8xB3_exact_counts")

    s_b24 = check_valid_point_set(B24, "B24", 24, 171, 6, 2, True, True)
    require(s_b24["L2"] == 0 and s_b24["eq"] == 57 and s_b24["M_plus"] == 195, "B24_exact_counts")

    b8_sq = build_minkowski_z(CS_B8_2, B8)
    s_b8_2 = check_valid_point_set(b8_sq, "B8_sq", 64, 960, 15, 2, True, True)
    require(s_b8_2["L2"] == 0 and s_b8_2["eq"] == 320 and s_b8_2["M_plus"] == 1024, "B8_sq_exact_counts")

    # 4. Exact A_d = sum c_j B_3 family checks (d = 1, 2, 3)
    s_a1 = check_valid_point_set(build_minkowski_z(CS_A[:1], B3), "A1", 3, 3, 1, 2, True, True)
    s_a2 = check_valid_point_set(build_minkowski_z(CS_A[:2], B3), "A2", 9, 27, 3, 2, True, True)
    s_a3 = check_valid_point_set(build_minkowski_z(CS_A[:3], B3), "A3", 27, 192, 7, 2, True, True)
    require(s_a3["L2"] == 0 and s_a3["eq"] == 63, "A3_exact_counts")

    # 5. InGeneralPosition-only (maxC = 3) comparison R_1, R_2, R_3
    s_r1 = check_valid_point_set(B4, "R1", 4, 8, 1, 3, True, True)
    s_r2 = check_valid_point_set(build_minkowski_z(CS_R[:2], B4), "R2", 16, 104, 3, 3, True, True)
    s_r3 = check_valid_point_set(build_minkowski_z(CS_R[:3], B4), "R3", 64, 1088, 7, 3, True, True)

    # 6. Exact 1-step bisector generation witness verification
    sw_b8 = find_deterministic_witness_S(s_b8)
    b8_S_len, b8_S_cov = verify_onestep_bisector_witness(s_b8, sw_b8, "B8")
    sw_a3 = find_deterministic_witness_S(s_a3)
    a3_S_len, a3_S_cov = verify_onestep_bisector_witness(s_a3, sw_a3, "A3")
    sw_b8_2 = find_deterministic_witness_S(s_b8_2)
    b8_2_S_len, b8_2_S_cov = verify_onestep_bisector_witness(s_b8_2, sw_b8_2, "B8_sq")

    for stats, total, least, cap in [
        (s_b8, 24, 3, 2), (s_b8x3, 168, 7, 2), (s_b24, 171, 6, 2),
        (s_b8_2, 960, 15, 2), (s_a1, 3, 1, 2), (s_a2, 27, 3, 2),
        (s_a3, 192, 7, 2), (s_r1, 8, 1, 3), (s_r2, 104, 3, 3), (s_r3, 1088, 7, 3),
    ]:
        require((stats["T"], stats["min_t"], stats["maxC"]) == (total, least, cap),
                "exact_profile", f"n={stats['n']}")

    # 7. Exact Q(zeta) STS(7) Fano non-realizability
    sts7_null = verify_sts7_nonrealizable()

    # Display exponents (human-readable floats alongside exact integer bases/counts)
    exp_b8 = math.log(s_b8["M_plus"]) / math.log(s_b8["n"])
    exp_a = math.log(6) / math.log(3)
    exp_b24 = math.log(s_b24["M_plus"]) / math.log(s_b24["n"])
    exp_r = math.log(10) / math.log(4)

    print("=== ERDOS #654 COMPUTE EXACT GATE-0 VERIFICATION ===")
    print(f"Fe26 (m=10, n={fe26_s['n']}): T={fe26_s['T']} max_d={fe26_s['max_d']} col3={fe26_s['col3']} conc4={fe26_s['conc4']} maxC={fe26_s['maxC']}")
    print(f"B8 symbolic identities verified: {b8_sym}/8")
    print(f"B8    (n={s_b8['n']:2d}): T={s_b8['T']:4d} (T/n^2={s_b8['T']/s_b8['n']**2:.4f}) min_t={s_b8['min_t']:2d} L1={s_b8['L1']:4d} L2={s_b8['L2']} eq={s_b8['eq']:3d} M+={s_b8['M_plus']:4d} (exp={exp_b8:.5f}) col3=0 conc4=0 maxC={s_b8['maxC']}")
    print(f"B8xB3 (n={s_b8x3['n']:2d}): T={s_b8x3['T']:4d} (T/n^2={s_b8x3['T']/s_b8x3['n']**2:.4f}) min_t={s_b8x3['min_t']:2d} L1={s_b8x3['L1']:4d} L2={s_b8x3['L2']} eq={s_b8x3['eq']:3d} M+={s_b8x3['M_plus']:4d} col3=0 conc4=0 maxC={s_b8x3['maxC']}")
    print(f"B24   (n={s_b24['n']:2d}): T={s_b24['T']:4d} (T/n^2={s_b24['T']/s_b24['n']**2:.4f}) min_t={s_b24['min_t']:2d} L1={s_b24['L1']:4d} L2={s_b24['L2']} eq={s_b24['eq']:3d} M+={s_b24['M_plus']:4d} (exp={exp_b24:.5f}) col3=0 conc4=0 maxC={s_b24['maxC']}")
    print(f"B8^2  (n={s_b8_2['n']:2d}): T={s_b8_2['T']:4d} (T/n^2={s_b8_2['T']/s_b8_2['n']**2:.4f}) min_t={s_b8_2['min_t']:2d} L1={s_b8_2['L1']:4d} L2={s_b8_2['L2']} eq={s_b8_2['eq']:3d} M+={s_b8_2['M_plus']:4d} col3=0 conc4=0 maxC={s_b8_2['maxC']}")
    print(f"A1    (n={s_a1['n']:2d}): T={s_a1['T']:4d} min_t={s_a1['min_t']:2d} L1={s_a1['L1']:4d} L2={s_a1['L2']} eq={s_a1['eq']:3d} col3=0 conc4=0 maxC={s_a1['maxC']}")
    print(f"A2    (n={s_a2['n']:2d}): T={s_a2['T']:4d} min_t={s_a2['min_t']:2d} L1={s_a2['L1']:4d} L2={s_a2['L2']} eq={s_a2['eq']:3d} col3=0 conc4=0 maxC={s_a2['maxC']}")
    print(f"A3    (n={s_a3['n']:2d}): T={s_a3['T']:4d} (T/n^2={s_a3['T']/s_a3['n']**2:.4f}) min_t={s_a3['min_t']:2d} L1={s_a3['L1']:4d} L2={s_a3['L2']} eq={s_a3['eq']:3d} (exp={exp_a:.5f}) col3=0 conc4=0 maxC={s_a3['maxC']}")
    print(f"R1    (n={s_r1['n']:2d}): T={s_r1['T']:4d} min_t={s_r1['min_t']:2d} L1={s_r1['L1']:4d} L2={s_r1['L2']:2d} eq={s_r1['eq']:3d} col3=0 conc4=0 maxC={s_r1['maxC']}")
    print(f"R2    (n={s_r2['n']:2d}): T={s_r2['T']:4d} min_t={s_r2['min_t']:2d} L1={s_r2['L1']:4d} L2={s_r2['L2']:2d} eq={s_r2['eq']:3d} col3=0 conc4=0 maxC={s_r2['maxC']}")
    print(f"R3    (n={s_r3['n']:2d}): T={s_r3['T']:4d} min_t={s_r3['min_t']:2d} L1={s_r3['L1']:4d} L2={s_r3['L2']:3d} eq={s_r3['eq']:3d} (exp={exp_r:.5f}) col3=0 conc4=0 maxC={s_r3['maxC']}")
    print(f"1-step bisector witnesses: B8 |S|={b8_S_len}/8 (min_cov={b8_S_cov}), A3 |S|={a3_S_len}/27 (min_cov={a3_S_cov}), B8^2 |S|={b8_2_S_len}/64 (min_cov={b8_2_S_cov})")
    print(f"STS(7) Fano exact Q(zeta) max_nullity = {sts7_null} across all 128 orientations")
    print("ALL_CHECKS_PASSED")

    script_path = os.path.abspath(__file__)
    with open(script_path, "rb") as f:
        script_sha = hashlib.sha256(f.read()).hexdigest()

    constants = {
        "script": os.path.basename(script_path),
        "script_sha256": script_sha,
        "fe26_n": fe26_s["n"],
        "fe26_max_d": fe26_s["max_d"],
        "fe26_col3": fe26_s["col3"],
        "fe26_conc4": fe26_s["conc4"],
        "fe26_maxC": fe26_s["maxC"],
        "b8_sym_identities": b8_sym,
        "b8_n": s_b8["n"],
        "b8_T": s_b8["T"],
        "b8_min_t": s_b8["min_t"],
        "b8_L1": s_b8["L1"],
        "b8_L2": s_b8["L2"],
        "b8_eq": s_b8["eq"],
        "b8_M_plus": s_b8["M_plus"],
        "b8_exp": f"{exp_b8:.5f}",
        "b8x3_n": s_b8x3["n"],
        "b8x3_T": s_b8x3["T"],
        "b8x3_min_t": s_b8x3["min_t"],
        "b8x3_eq": s_b8x3["eq"],
        "b24_n": s_b24["n"],
        "b24_T": s_b24["T"],
        "b24_min_t": s_b24["min_t"],
        "b24_eq": s_b24["eq"],
        "b24_M_plus": s_b24["M_plus"],
        "b24_exp": f"{exp_b24:.5f}",
        "b8_sq_n": s_b8_2["n"],
        "b8_sq_T": s_b8_2["T"],
        "b8_sq_T_over_n2": f"{s_b8_2['T'] / (s_b8_2['n'] ** 2):.4f}",
        "b8_sq_min_t": s_b8_2["min_t"],
        "b8_sq_L1": s_b8_2["L1"],
        "b8_sq_L2": s_b8_2["L2"],
        "b8_sq_eq": s_b8_2["eq"],
        "b8_sq_M_plus": s_b8_2["M_plus"],
        "a3_n": s_a3["n"],
        "a3_T": s_a3["T"],
        "a3_min_t": s_a3["min_t"],
        "a3_eq": s_a3["eq"],
        "a_exp": f"{exp_a:.5f}",
        "r2_n": s_r2["n"],
        "r2_T": s_r2["T"],
        "r2_eq": s_r2["eq"],
        "r2_maxC": s_r2["maxC"],
        "r3_n": s_r3["n"],
        "r3_T": s_r3["T"],
        "r3_maxC": s_r3["maxC"],
        "r_exp": f"{exp_r:.5f}",
        "b8_onestep_S": b8_S_len,
        "a3_onestep_S": a3_S_len,
        "b8_sq_onestep_S": b8_2_S_len,
        "b8_sq_onestep_frac": f"{b8_2_S_len / s_b8_2['n']:.3f}",
        "sts7_max_nullity": sts7_null,
    }
    if write_constants_path:
        with open(write_constants_path, "w", encoding="utf-8") as cf:
            json.dump(constants, cf, indent=2, sort_keys=True)
            cf.write("\n")
    return constants


def run_self_test(fault_name=None):
    """
    Direction-aware self-test mutating real inputs to check_valid_point_set and
    verify_onestep_bisector_witness.
    - When fault_name is specified (single planted fault mode): must exit 10 with VIOLATION:.
    - When fault_name is None (full self-test mode): runs all 5 planted faults (verifying each
      raises VerificationViolation), prints each VIOLATION: record, and restores positive control
      on B8 (printing CONTROL_OK and exiting 0).
    """
    faults = [
        (
            "planted_collinear_B8",
            lambda: check_valid_point_set(
                B8[:7] + [(2, 6)], "B8_col", 8, 1, 0, 2, True, True
            ),
        ),
        (
            "planted_concyclic_rect",
            lambda: check_valid_point_set(
                [(0, 0), (1, 0), (0, 1), (1, 1)], "rect", 4, 0, 0, 2, True, False
            ),
        ),
        (
            "planted_circle_mult3_R1",
            lambda: check_valid_point_set(B4, "R1_as_maxC2", 4, 8, 1, 2, True, True),
        ),
        (
            "planted_tightened_T_bound",
            lambda: check_valid_point_set(B8, "B8_tight", 8, 25, 3, 2, True, True),
        ),
        (
            "planted_insufficient_onestep_S",
            lambda: verify_onestep_bisector_witness(
                evaluate_exact_lattice(B8, True), [0, 1, 2], "B8_badS"
            ),
        ),
    ]

    if fault_name is not None:
        lookup = dict(faults)
        if fault_name not in lookup:
            print(f"Unknown fault: {fault_name}", file=sys.stderr)
            raise SystemExit(2)
        try:
            lookup[fault_name]()
        except VerificationViolation as exc:
            print(f"VIOLATION: {fault_name}: {exc}", file=sys.stderr)
            raise SystemExit(VIOLATION_EXIT)
        print(f"SELF_TEST_ERROR: planted fault {fault_name} did not fail!", file=sys.stderr)
        raise SystemExit(1)

    # Full self-test: verify every planted fault triggers VerificationViolation, then positive control
    for name, fn in faults:
        caught = False
        try:
            fn()
        except VerificationViolation as exc:
            caught = True
            print(f"VIOLATION: {name}: {exc}")
        if not caught:
            print(f"SELF_TEST_ERROR: planted fault {name} unexpectedly passed!", file=sys.stderr)
            raise SystemExit(VIOLATION_EXIT)

    # Positive control: restore valid B8 and valid 1-step witness
    ctrl_stats = check_valid_point_set(B8, "B8_control", 8, 24, 3, 2, True, True)
    verify_onestep_bisector_witness(ctrl_stats, find_deterministic_witness_S(ctrl_stats), "B8_control")
    print("CONTROL_OK")


def main():
    parser = argparse.ArgumentParser(description="Erdos #654 exact Gate-0 verifier")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault self-test")
    parser.add_argument("--plant-fault", type=str, default=None, help="Run a single named planted fault (exits 10)")
    parser.add_argument("--write-constants", type=str, default=None, help="Write constants.json manifest")
    parser.add_argument("--control", action="store_true", help="Test all faults and restore B8")
    args = parser.parse_args()

    if args.plant_fault is not None:
        run_self_test(args.plant_fault)
        return
    if args.self_test:
        run_self_test(None if args.control else "planted_tightened_T_bound")
        return

    try:
        run_all_checks(write_constants_path=args.write_constants)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}", file=sys.stderr)
        raise SystemExit(VIOLATION_EXIT)


if __name__ == "__main__":
    main()
