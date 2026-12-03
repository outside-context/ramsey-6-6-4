#!/usr/bin/env python3
r"""Independent Gate 2 verification of R(6, 6; 4) >= 633 via PGL(2, 631) coloring.

Hardened for `python -O`: uses explicit checks and `raise SystemExit(1)` instead
of bare `assert`. Independently verifies:
  1. q = 631 is prime and exact modular inverses over F_631.
  2. Exact bit-for-bit extraction of `colChunk` and `invChunk` from RamseyData.lean
     matches the 631-entry coloring table.
  3. Cross-ratio S_3 invariance on all 629 elements of F_631 \ {0, 1}.
  4. Exhaustive verification of all 106 S_3-reduced class representatives
     (covering all C(629, 3) = 41,278,754 PGL-normalized 6-subsets, hence all
     C(632, 6) = 86,423,593,542,132 6-subsets of Fin 632 by sharp 3-transitivity).
  5. Direct unnormalized vertex-level spot check on 50,000 random 6-subsets of
     Fin 632 using raw homogeneous determinants without any symmetry reduction.
"""
import json
import random
import re
import sys
from pathlib import Path

Q = 631
N = 632


def fail(msg: str) -> None:
    print(f"FAIL: {msg}", file=sys.stderr)
    raise SystemExit(1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def eval_bin_tree(expr: str, k: int) -> int:
    """Evaluate a pure `(cond (Nat.blt k mid) lhs rhs)` tree from RamseyData.lean."""
    s = expr.strip()
    if s.isdigit():
        return int(s)
    if not s.startswith("(cond (Nat.blt k "):
        fail(f"Unexpected tree syntax: {s[:60]}")
    # Parse mid
    m = re.match(r"^\(cond \(Nat\.blt k (\d+)\) ", s)
    if not m:
        fail(f"Failed to parse blt bound: {s[:60]}")
    mid = int(m.group(1))
    rest = s[m.end():-1]  # strip outer ')'
    # Split rest into two balanced expressions
    depth = 0
    split_pos = -1
    for i, ch in enumerate(rest):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                split_pos = i + 1
                break
        elif ch == " " and depth == 0:
            split_pos = i
            break
    if split_pos == -1:
        fail(f"Could not split cond branches: {rest[:60]}")
    lhs = rest[:split_pos].strip()
    rhs = rest[split_pos:].strip()
    return eval_bin_tree(lhs, k) if k < mid else eval_bin_tree(rhs, k)


def hom_det(a: int, b: int) -> int:
    ax, ay = (1, 0) if a == Q else (a, 1)
    bx, by = (1, 0) if b == Q else (b, 1)
    return (ax * by - ay * bx) % Q


def main() -> None:
    root = Path(__file__).resolve().parent
    if not is_prime(Q):
        fail(f"Q={Q} is not prime")

    # 1. Extract colChunk & invChunk directly from RamseyData.lean (no solver imports!)
    rd_text = (root / "RamseyData.lean").read_text()
    m_col = re.search(r"def colChunk \(k : Nat\) : Nat := (.+)", rd_text)
    m_inv = re.search(r"def invChunk \(k : Nat\) : Nat := (.+)", rd_text)
    if not m_col or not m_inv:
        fail("Could not find colChunk/invChunk in RamseyData.lean")
    if "def colBit (a : Nat) : Bool := Nat.beq (((colChunk (a / 64)) / (2 ^ (a % 64))) % 2) 1" not in rd_text:
        fail("Unexpected colBit accessor definition in RamseyData.lean")
    if "def invNat (a : Nat) : Nat := ((invChunk (a / 20)) / (2 ^ (10 * (a % 20)))) % 1024" not in rd_text:
        fail("Unexpected invNat accessor definition in RamseyData.lean")
    col_tree = m_col.group(1)
    inv_tree = m_inv.group(1)

    # Reconstruct inv[a] and col[a] directly from RamseyData.lean definitions
    inv = [0] * Q
    for a in range(1, Q):
        chunk = eval_bin_tree(inv_tree, a // 20)
        iv = (chunk >> (10 * (a % 20))) & 1023
        if iv <= 0 or iv >= Q or (a * iv) % Q != 1:
            fail(f"Bad inverse in RamseyData.lean for a={a}: inv={iv}")
        inv[a] = iv

    col = [0] * Q
    for a in range(Q):
        chunk = eval_bin_tree(col_tree, a // 64)
        col[a] = (chunk >> (a % 64)) & 1

    # 2. Verify full S_3 cross-ratio invariance on all lambda in {2..Q-1}
    seen = [False] * Q
    reps = []
    for a in range(2, Q):
        ia = inv[a]
        oma = (1 - a) % Q
        ioma = inv[oma]
        am1 = (a - 1) % Q
        iam1 = inv[am1]
        orbit = [a, ia, oma, ioma, (a * iam1) % Q, (am1 * ia) % Q]
        for v in orbit:
            if v < 2 or v >= Q:
                fail(f"Degenerate cross-ratio orbit value {v} for a={a}")
            if col[v] != col[a]:
                fail(f"Coloring not S_3 invariant: col[{a}]={col[a]} != col[{v}]={col[v]}")
        if not seen[a]:
            reps.append(a)
            for v in orbit:
                seen[v] = True

    if len(reps) != 106:
        fail(f"Expected 106 cross-ratio classes for q=631, got {len(reps)}")

    # 3. Exhaustive check over all 106 class reps (all pairs y < z in F_631 \ {0, 1, x})
    total_cands = 0
    total_pairs_checked = 0
    for x in reps:
        c = col[x]
        xm1 = x - 1
        x_over_xm1 = (x * inv[xm1]) % Q
        cands = []
        for y in range(2, Q):
            if y == x:
                continue
            if col[y] != c:
                continue
            iy = inv[y]
            if col[(x * iy) % Q] != c:
                continue
            ym1 = y - 1
            if col[(x_over_xm1 * ym1 * iy) % Q] != c:
                continue
            iym1 = inv[ym1]
            if col[(xm1 * iym1) % Q] != c:
                continue
            cands.append((y, iy, iym1))
        total_cands += len(cands)
        for i in range(len(cands)):
            y, iy, iym1 = cands[i]
            ym1 = y - 1
            y_over_ym1 = (y * iym1) % Q
            y_m_x = (y - x) % Q
            i_ymx = inv[y_m_x]
            for j in range(i + 1, len(cands)):
                total_pairs_checked += 1
                z, iz, izm1 = cands[j]
                if col[(y * iz) % Q] != c:
                    continue
                zm1 = z - 1
                if col[(ym1 * izm1) % Q] != c:
                    continue
                if col[(y_over_ym1 * zm1 * iz) % Q] != c:
                    continue
                z_m_x = (z - x) % Q
                z_m_y = z - y
                if col[(z_m_x * inv[z_m_y]) % Q] != c:
                    continue
                if col[(y * z_m_x * iz * i_ymx) % Q] != c:
                    continue
                if col[(ym1 * z_m_x * izm1 * i_ymx) % Q] != c:
                    continue
                fail(f"Monochromatic K_6^(4) found at (inf,0,1,{x},{y},{z}) color={c}")

    # 4. Direct unnormalized vertex-level check on 50,000 random 6-subsets of Fin 632
    def raw_color4(a: int, b: int, c_pt: int, d: int) -> int:
        num = (hom_det(a, c_pt) * hom_det(b, d)) % Q
        den = (hom_det(a, d) * hom_det(b, c_pt)) % Q
        if den == 0:
            fail(f"Zero denominator on ({a},{b},{c_pt},{d})")
        lam = (num * inv[den]) % Q
        if lam < 2:
            fail(f"Degenerate cross-ratio {lam} on ({a},{b},{c_pt},{d})")
        return col[lam]

    rng = random.Random(20261203)
    for trial in range(50000):
        pts = sorted(rng.sample(range(N), 6))
        colors_seen = set()
        for i in range(6):
            for j in range(i + 1, 6):
                for k in range(j + 1, 6):
                    for l in range(k + 1, 6):
                        colors_seen.add(raw_color4(pts[i], pts[j], pts[k], pts[l]))
                        if len(colors_seen) == 2:
                            break
                    if len(colors_seen) == 2:
                        break
                if len(colors_seen) == 2:
                    break
            if len(colors_seen) == 2:
                break
        if len(colors_seen) != 2:
            fail(f"Unnormalized random trial {trial}: monochromatic 6-set {pts} color={colors_seen}")

    # 5. Also confirm Challenge.lean states Fin 632 and card 6 / card 4
    ch_text = (root / "Challenge.lean").read_text()
    if "Fin 632" not in ch_text or "S.card = 6" not in ch_text or "e.card = 4" not in ch_text:
        fail("Challenge.lean missing expected R(6,6;4) >= 633 signature elements")

    print(
        json.dumps(
            {
                "status": "PASS",
                "q": Q,
                "n_points": N,
                "ramsey_bound": "R(6,6;4) >= 633",
                "cross_ratio_classes": len(reps),
                "color0_classes": sum(1 for r in reps if col[r] == 0),
                "color1_classes": sum(1 for r in reps if col[r] == 1),
                "surviving_y_cands": total_cands,
                "pairs_checked": total_pairs_checked,
                "unnormalized_random_6sets_checked": 50000,
                "monochromatic_6sets_found": 0,
            }
        )
    )


if __name__ == "__main__":
    main()
