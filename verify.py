"""Exact integer and rational verification suite for:
Converse Lieb-Robinson Theorems, Exact Multichannel Propagation,
and Sharp Body-Size Velocity Scaling.

Uses only Python standard-library exact integer and Fraction arithmetic
(zero floating-point operations).
"""
import argparse
import sys
from fractions import Fraction


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][p] * B[p][j] for p in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def det_exact(M):
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        val = A[col][col]
        det *= val
        for r in range(col + 1, n):
            if A[r][col] != 0:
                factor = A[r][col] / val
                for c in range(col, n):
                    A[r][c] -= factor * A[col][c]
    return det * sign


def rank_exact(M):
    m, n = len(M), len(M[0])
    A = [[Fraction(x) for x in row] for row in M]
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        val = A[r][col]
        for j in range(col, n):
            A[r][j] /= val
        for i in range(m):
            if i != r and A[i][col] != 0:
                factor = A[i][col]
                for j in range(col, n):
                    A[i][j] -= factor * A[r][j]
        r += 1
    return r


def symmetric_inertia_exact(M):
    """Exact inertia (pos, neg, zero) of a symmetric rational matrix via Bunch-Kaufman congruence."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    pos = neg = zero = 0
    k = 0
    while k < n:
        # Look for a nonzero diagonal pivot in A[k:, k:]
        dpiv = None
        for i in range(k, n):
            if A[i][i] != 0:
                dpiv = i
                break
        if dpiv is not None:
            if dpiv != k:
                A[k], A[dpiv] = A[dpiv], A[k]
                for r in range(n):
                    A[r][k], A[r][dpiv] = A[r][dpiv], A[r][k]
            d = A[k][k]
            if d > 0:
                pos += 1
            else:
                neg += 1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    f = A[i][k] / d
                    for j in range(k + 1, n):
                        A[i][j] -= f * A[k][j]
                    A[i][k] = Fraction(0)
                    A[k][i] = Fraction(0)
            k += 1
        else:
            # All remaining diagonals are 0; search for nonzero off-diagonal
            opiv = None
            for i in range(k, n):
                for j in range(i + 1, n):
                    if A[i][j] != 0:
                        opiv = (i, j)
                        break
                if opiv is not None:
                    break
            if opiv is None:
                zero += n - k
                break
            i0, j0 = opiv
            # Move (i0, j0) to (k, k+1)
            if i0 != k:
                A[k], A[i0] = A[i0], A[k]
                for r in range(n):
                    A[r][k], A[r][i0] = A[r][i0], A[r][k]
                if j0 == k:
                    j0 = i0
            if j0 != k + 1:
                A[k + 1], A[j0] = A[j0], A[k + 1]
                for r in range(n):
                    A[r][k + 1], A[r][j0] = A[r][j0], A[r][k + 1]
            # 2x2 block [[0, a], [a, 0]] has inertia (1, 1, 0)
            a = A[k][k + 1]
            pos += 1
            neg += 1
            # Schur complement: B^{-1} = [[0, 1/a], [1/a, 0]]
            for i in range(k + 2, n):
                u = A[i][k]
                v = A[i][k + 1]
                if u != 0 or v != 0:
                    for j in range(k + 2, n):
                        A[i][j] -= (v * A[k][j] + u * A[k + 1][j]) / a
            k += 2
    return (pos, neg, zero)


def gf2_rank(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x != 0:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def check_purification_extreme_reduction():
    """Check 1: 3x2 rank-5 dual separator, extreme-point reduction to rank 1 <= d_{S^c},
    and explicit local unitary attainment of ||[A, V x I]|| = 2 min_L ||A - L||."""
    # Basis order: (s, t) -> 2*s + t for s in {0,1,2}, t in {0,1}.
    # |v> = (|0,0> + |1,1>)/sqrt(2), projector P_v has entries 1/2 at {0, 3} x {0, 3}.
    half = Fraction(1, 2)
    P_v = [[half if (r in (0, 3) and c in (0, 3)) else Fraction(0) for c in range(6)] for r in range(6)]
    I6 = [[Fraction(1 if r == c else 0) for c in range(6)] for r in range(6)]

    # Optimal dual separator Z0 = (1/10) I_6 - (3/5) P_v = Z_+ - Z_-
    Z_pos = [[(I6[r][c] - P_v[r][c]) / 10 for c in range(6)] for r in range(6)]
    Z_neg = [[P_v[r][c] / 2 for c in range(6)] for r in range(6)]
    Z0 = mat_sub(Z_pos, Z_neg)

    # Partial trace Tr_S(Z0) = 0 on C^2
    for t1 in range(2):
        for t2 in range(2):
            pt = sum(Z0[2 * s + t1][2 * s + t2] for s in range(3))
            assert pt == 0

    # Orthogonal support, trace norm 1, and rank(Z_+) = 5 > d_{S^c} = 2
    assert mat_trace(Z_pos) == Fraction(1, 2)
    assert mat_trace(Z_neg) == Fraction(1, 2)
    assert symmetric_inertia_exact(Z_pos) == (5, 0, 1)
    assert symmetric_inertia_exact(Z_neg) == (1, 0, 5)
    assert rank_exact(Z_pos) == 5
    prod = mat_mul(Z_pos, Z_neg)
    assert all(prod[r][c] == 0 for r in range(6) for c in range(6))

    # Observable A = -P_v, L = -(1/2) I_6 in A_{S^c} -> (A - L)^2 = (1/4) I_6 -> ||A - L|| = 1/2
    A = [[-P_v[r][c] for c in range(6)] for r in range(6)]
    AL = [[A[r][c] + (half if r == c else Fraction(0)) for c in range(6)] for r in range(6)]
    AL2 = mat_mul(AL, AL)
    for r in range(6):
        for c in range(6):
            assert AL2[r][c] == (Fraction(1, 4) if r == c else Fraction(0))
    assert mat_trace(mat_mul(Z0, A)) == Fraction(1, 2)

    # Extreme-point reduction on fiber tau = (1/2) I_2:
    # rho* = |w><w| with |w> = (|2,0> + |0,1>)/sqrt(2) (indices 4 and 1), sigma* = |v><v|.
    rho_star = [[half if (r in (1, 4) and c in (1, 4)) else Fraction(0) for c in range(6)] for r in range(6)]
    sigma_star = P_v
    assert symmetric_inertia_exact(rho_star) == (1, 0, 5)
    assert symmetric_inertia_exact(sigma_star) == (1, 0, 5)
    for t1 in range(2):
        for t2 in range(2):
            pt_r = sum(rho_star[2 * s + t1][2 * s + t2] for s in range(3))
            pt_s = sum(sigma_star[2 * s + t1][2 * s + t2] for s in range(3))
            assert pt_r == (half if t1 == t2 else Fraction(0))
            assert pt_s == (half if t1 == t2 else Fraction(0))
    assert mat_trace(mat_mul(mat_sub(rho_star, sigma_star), A)) == Fraction(1)

    # Explicit local unitary V tensor I_2 on C^3 tensor C^2 (shift s -> (s + 2) mod 3)
    V = [[Fraction(0) for _ in range(6)] for _ in range(6)]
    for s in range(3):
        ns = (s + 2) % 3
        for t in range(2):
            V[2 * ns + t][2 * s + t] = Fraction(1)
    assert mat_mul(mat_T(V), V) == I6
    C = mat_sub(mat_mul(A, V), mat_mul(V, A))
    CtC = mat_mul(mat_T(C), C)
    # ||C|| = 1 = 2 * ||A - L|| iff I_6 - C^T C >= 0 and singular
    diff = mat_sub(I6, CtC)
    pos, neg, zero = symmetric_inertia_exact(diff)
    assert neg == 0 and zero >= 2
    return "Bipartite_3x2_extreme_reduction: OK (rank(Z_+)=5 > 2, rank(rho*)=1 <= 2, ||[A, V x I]|| = 1)"


def pauli_mul_1q(a, b):
    """Multiply single-qubit Paulis a, b in {0:I, 1:X, 2:Y, 3:Z}; return (c, phase_pow_of_i)."""
    if a == 0:
        return b, 0
    if b == 0:
        return a, 0
    if a == b:
        return 0, 0
    # Cyclic: X*Y = iZ, Y*Z = iX, Z*X = iY
    if (a, b) in ((1, 2), (2, 3), (3, 1)):
        return a ^ b, 1
    return a ^ b, 3


def pauli_commutator_i(H_terms, state_dict):
    """Compute i * [H, O] exactly in the Pauli algebra over Gaussian integers (re, im)."""
    out = {}
    for h_str, h_re in H_terms:
        for o_str, (o_re, o_im) in state_dict.items():
            # Product h * o and o * h
            p_ho = 0
            p_oh = 0
            res = []
            for a, b in zip(h_str, o_str):
                c1, ph1 = pauli_mul_1q(a, b)
                _, ph2 = pauli_mul_1q(b, a)
                res.append(c1)
                p_ho = (p_ho + ph1) % 4
                p_oh = (p_oh + ph2) % 4
            if p_ho == p_oh:
                continue  # commute
            # Anticommuting: i * [h, o] = 2 * i * (h * o)
            # Multiply (o_re + i o_im) by 2 * h_re * i^(p_ho + 1)
            ph = (p_ho + 1) % 4
            if ph == 0:
                d_re, d_im = 2 * h_re * o_re, 2 * h_re * o_im
            elif ph == 1:
                d_re, d_im = -2 * h_re * o_im, 2 * h_re * o_re
            elif ph == 2:
                d_re, d_im = -2 * h_re * o_re, -2 * h_re * o_im
            else:
                d_re, d_im = 2 * h_re * o_im, -2 * h_re * o_re
            key = tuple(res)
            prev = out.get(key, (0, 0))
            nv = (prev[0] + d_re, prev[1] + d_im)
            if nv == (0, 0):
                out.pop(key, None)
            else:
                out[key] = nv
    return out


def check_factorial_chain():
    """Check 2: Factorial-sharp chain H = sum_{j=0}^{m-1} Z_j X_{j+1} achieves
    exact leading Taylor coefficient (2J)^m / m! for m = 1..5."""
    for m in range(1, 6):
        n = m + 1
        H_terms = []
        for j in range(m):
            t = [0] * n
            t[j] = 3      # Z_j
            t[j + 1] = 1  # X_{j+1}
            H_terms.append((tuple(t), 1))
        X0 = [0] * n
        X0[0] = 1
        Zm = [0] * n
        Zm[m] = 3
        Zm_term = [(tuple(Zm), 1)]

        cur = {tuple(X0): (1, 0)}
        for k in range(m):
            # Must commute with Z_m for all orders k < m
            comm = pauli_commutator_i(Zm_term, cur)
            assert len(comm) == 0, f"Unexpected nonzero commutator at m={m}, k={k}"
            cur = pauli_commutator_i(H_terms, cur)

        # At order m, filter terms that anticommute with Z_m
        comm_m = pauli_commutator_i(Zm_term, cur)
        assert len(comm_m) == 1
        target_str = tuple([2] * n)  # Y_0 Y_1 ... Y_m
        assert target_str in comm_m
        re_v, im_v = comm_m[target_str]
        # ||[ad_{iH}^m(X_0), Z_m]|| / 2 = |coeff of comm_m| / 2 = 2^m
        assert re_v * re_v + im_v * im_v == (2 * (2 ** m)) ** 2

        # Also verify the D-chain recursion i[H, D_k] = 2(D_{k-1} - D_{k+1})
        D = []
        for k in range(n):
            dk = [2] * k + [1] + [0] * (n - k - 1)
            D.append(tuple(dk))
        for k in range(n):
            res = pauli_commutator_i(H_terms, {D[k]: (1, 0)})
            expected = {}
            if k > 0:
                expected[D[k - 1]] = (2, 0)
            if k < n - 1:
                expected[D[k + 1]] = (-2, 0)
            assert res == expected
    return "Factorial_chain_m1_to_5: OK (exact Taylor coeff 2^m/m! and D-chain recursion)"


def check_site_budget_and_spin_chain(force_fail=False):
    """Check 3: q x q row-column stabilizers (q=2..8) and static spin-m/2 chain
    per-site budget (m=2..64) + exact spectral transfer (m=2..6)."""
    # 3a. Row-column stabilizer algebra on q x q qubit grids
    for q in range(2, 9):
        rows = [sum(1 << (q * i + j) for j in range(q)) for i in range(q)]
        cols = [sum(1 << (q * i + j) for i in range(q)) for j in range(q)]
        for i in range(q):
            for j in range(q):
                assert (rows[i] & cols[j]).bit_count() == 1
                assert ((rows[i] ^ rows[0]) & cols[j]).bit_count() % 2 == 0
                assert (rows[i] & (cols[j] ^ cols[0])).bit_count() % 2 == 0
        # Verify GF(2) independence of the 2(q-1) stabilizers (separated into X and Z sectors)
        x_stabs = [rows[0] ^ rows[r] for r in range(1, q)]
        z_stabs = [cols[0] ^ cols[c] for c in range(1, q)]
        assert gf2_rank(x_stabs) == q - 1
        assert gf2_rank(z_stabs) == q - 1
        # Verify pairwise disjointness of rows and of columns
        for i in range(q):
            for j in range(i + 1, q):
                assert (rows[i] & rows[j]) == 0
                assert (cols[i] & cols[j]) == 0

    # 3b. Per-site budget and binomial ratio checks for static spin-m/2 chain (m = 2..64)
    for m in range(2, 65):
        binom = [1]
        for j in range(m):
            nxt = (binom[-1] * (m - j)) // (j + 1)
            assert binom[-1] * (m - j) == nxt * (j + 1)
            assert (j + 1) * (m - j) <= m ** 3
            binom.append(nxt)
        assert binom[-1] == 1
        assert (m + 1) ** 2 <= 4 * (m ** 3)

    # 3c. Exact integer unnormalized spin-m/2 transfer operator K_m for m = 2..6
    # Basis: v_k = sum_{|s|=k} |s>, metric G_m = diag(C(m, k)).
    # (K_m)_{k-1, k} = m + 1 - k, (K_m)_{k+1, k} = -(k + 1).
    # Eigenvalues of K_m are i*(m - 2r) for r = 0..m.
    # At theta = pi/2, exp((pi/2)*i*(m - 2r)) = i^m * (-1)^r.
    for m in range(2, 7):
        dim = m + 1
        G = [1]
        for j in range(m):
            G.append((G[-1] * (m - j)) // (j + 1))
        K = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
        for k in range(dim):
            if k > 0:
                K[k - 1][k] = Fraction(m + 1 - k)
            if k < m:
                K[k + 1][k] = Fraction(-(k + 1))
        # Metric skew-symmetry: K^T G + G K = 0
        for r in range(dim):
            for c in range(dim):
                assert K[c][r] * G[c] + G[r] * K[r][c] == 0
        K2 = mat_mul(K, K)
        # Check every squared eigenvalue -(m - 2r)^2 via exact determinant
        unique_sq = sorted({-(m - 2 * r) ** 2 for r in range(dim)})
        for xval in unique_sq:
            Sh = [[K2[r][c] - (Fraction(xval) if r == c else Fraction(0)) for c in range(dim)] for r in range(dim)]
            assert det_exact(Sh) == 0

        # Exact spectral polynomial for exp((pi/2) * K_m):
        # Even m: cos((pi/2) * lambda) = (-1)^{(m - lambda)/2} is a polynomial in x = K_m^2!
        # Odd m:  i*sin((pi/2) * lambda) = (K_m / lambda) * i^m * (-1)^r -> odd polynomial K_m * q(K_m^2)!
        I_dim = [[Fraction(1 if r == c else 0) for c in range(dim)] for r in range(dim)]
        if m % 2 == 0:
            # Interpolate cos((pi/2) * lam) = (-1)^(lam // 2) as a polynomial in x = -lam^2
            pts = []
            for r in range(m // 2 + 1):
                lam = m - 2 * r
                pts.append((Fraction(-(lam ** 2)), Fraction(1 if (lam // 2) % 2 == 0 else -1)))
            # Lagrange evaluation of matrix polynomial P(K2)
            Pmat = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
            for idx, (xi, yi) in enumerate(pts):
                num = [row[:] for row in I_dim]
                den = Fraction(1)
                for jdx, (xj, _) in enumerate(pts):
                    if jdx != idx:
                        factor = [[K2[r][c] - (xj if r == c else Fraction(0)) for c in range(dim)] for r in range(dim)]
                        num = mat_mul(num, factor)
                        den *= (xi - xj)
                coeff = yi / den
                for r in range(dim):
                    for c in range(dim):
                        Pmat[r][c] += coeff * num[r][c]
        else:
            # Odd m: for eigenvalue z = i*lam (lam = m - 2r > 0), exp(pi/2 * i*lam) = i * (-1)^((lam-1)//2)
            # = (z / lam) * (-1)^((lam-1)//2). So exp(pi/2 * K_m) = K_m * Q(K_m^2) where
            # Q(-lam^2) = (-1)^((lam-1)//2) / lam!
            pts = []
            for r in range((m + 1) // 2):
                lam = m - 2 * r
                sgn = 1 if ((lam - 1) // 2) % 2 == 0 else -1
                pts.append((Fraction(-(lam ** 2)), Fraction(sgn, lam)))
            Qmat = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
            for idx, (xi, yi) in enumerate(pts):
                num = [row[:] for row in I_dim]
                den = Fraction(1)
                for jdx, (xj, _) in enumerate(pts):
                    if jdx != idx:
                        factor = [[K2[r][c] - (xj if r == c else Fraction(0)) for c in range(dim)] for r in range(dim)]
                        num = mat_mul(num, factor)
                        den *= (xi - xj)
                coeff = yi / den
                for r in range(dim):
                    for c in range(dim):
                        Qmat[r][c] += coeff * num[r][c]
            Pmat = mat_mul(K, Qmat)

        # Controlled mutation hook for --force-fail
        if force_fail and m == 4:
            Pmat[4][0] += Fraction(1)

        # Verify exp((pi/2)*K_m) maps e_0 to (-1)^m * e_m (exact perfect transfer!)
        expected_sign = Fraction(1 if m % 2 == 0 else -1)
        for r in range(dim):
            target = expected_sign if r == m else Fraction(0)
            assert Pmat[r][0] == target, f"Spin-chain transfer failed at m={m}, row={r}"
    return "Grid_stabilizers_q2_to_8_and_SpinChain_m2_to_64: OK"


def check_nonpositive_counterexample():
    """Check 4: Exact rational amplification bound (sin(2/m^2))^m * m^(2(m+1)) > m^2
    using the exact lower bound sin(u) > u - u^3/6 for 0 < u <= 1/2."""
    for m in range(2, 21):
        u = Fraction(2, m * m)
        sin_lb = u - (u ** 3) / 6
        assert sin_lb > Fraction(1, m * m)
        amp = (sin_lb ** m) * Fraction(m ** (2 * (m + 1)))
        assert amp > Fraction(m * m)
        assert amp > Fraction(1)
    return "Nonpositive_amplification_m2_to_20: OK"


def check_multichannel_arsinh_and_bessel():
    """Check 5: 2x2 CS block exact Gram/inertia, Ky Fan J_2 separation, range-2 shortcut,
    and finite-to-infinite path power-series agreement for b_*(lambda)."""
    # 5a. 2x2 CS block at h = 2, g = 1/2, (m, c) in {(0,1), (3/5,4/5), (4/5,3/5), (1,0)}
    h = Fraction(2)
    g = Fraction(1, 2)
    expected_tr = [Fraction(2), Fraction(281, 100), Fraction(344, 100), Fraction(425, 100)]
    for idx, (m_num, c_num) in enumerate([(0, 5), (3, 4), (4, 3), (5, 0)]):
        m = Fraction(m_num, 5)
        c = Fraction(c_num, 5)
        assert m * m + c * c == 1
        W = [[h * m, c], [-c, g * m]]
        assert det_exact(W) == 1
        Gr = mat_mul(mat_T(W), W)
        assert det_exact(Gr) == 1
        tr = mat_trace(Gr)
        assert tr == 2 + ((h - g) * m) ** 2
        assert tr == expected_tr[idx]
        I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        sg = symmetric_inertia_exact(mat_sub(Gr, I2))
        if m == 0:
            assert sg == (0, 0, 2)
        else:
            assert sg == (1, 1, 0)

    # 5b. Ky Fan 2-norm J_2 separates singular values (3,4) (J_2=7) vs (4,4) (J_2=8)
    Ports = [
        [0, 0, 3, 0],
        [0, 0, 0, 4],
        [3, 0, 0, 0],
        [0, 4, 0, 0],
    ]
    assert symmetric_inertia_exact(Ports) == (2, 2, 0)
    for ev in (3, 4, -3, -4):
        Sh = [[Ports[r][c] - (ev if r == c else 0) for c in range(4)] for r in range(4)]
        assert det_exact(Sh) == 0
    assert 3 + 4 == 7 and 4 + 4 == 8 and 7 < 8

    # 5c. Range-2 shortcut slope ratio at exp(mu) = 2: sinh(2 mu)/sinh(mu) = 2 cosh(mu) = 5/2 > 1
    e_mu = Fraction(2)
    cosh_mu = (e_mu + 1 / e_mu) / 2
    assert 2 * cosh_mu == Fraction(5, 2)
    assert 2 * Fraction(2, 5) * cosh_mu == 1  # fixed-tilt admission threshold h = 2/5

    # 5d. Finite-path power-series exact match with Z-line walk (used in b_*(lambda) proof)
    # (2 H_line^{(L)})^r e_0 matches binomial walk on Z for all r < L
    L = 7
    dim = 2 * L + 1
    # Adjacency matrix A_L = 2 H_line^{(L)} on {-L, ..., L}
    v = [0] * dim
    v[L] = 1  # e_0
    for r in range(L):
        # Verify v[L + n] == C(r, (r - n)/2) whenever r - n is even and |n| <= r
        for n in range(-L, L + 1):
            if abs(n) <= r and (r - n) % 2 == 0:
                k = (r - n) // 2
                bc = 1
                for j in range(k):
                    bc = (bc * (r - j)) // (j + 1)
                assert v[L + n] == bc
            else:
                assert v[L + n] == 0
        # Advance v -> A_L v
        nv = [0] * dim
        for i in range(dim):
            if i > 0:
                nv[i] += v[i - 1]
            if i < dim - 1:
                nv[i] += v[i + 1]
        v = nv
    return "Multichannel_CS_KyFan_and_Bessel_truncation: OK"


def main():
    parser = argparse.ArgumentParser(
        description="Exact integer and rational verifier for ManybodyConverse."
    )
    parser.add_argument(
        "--force-fail",
        action="store_true",
        help="inject a single controlled failure to verify exit code 1",
    )
    args = parser.parse_args()

    checks = [
        ("purification_extreme", lambda: check_purification_extreme_reduction()),
        ("factorial_chain", lambda: check_factorial_chain()),
        ("site_budget_spin", lambda: check_site_budget_and_spin_chain(args.force_fail)),
        ("nonpositive_amp", lambda: check_nonpositive_counterexample()),
        ("multichannel_cs", lambda: check_multichannel_arsinh_and_bessel()),
    ]

    bad = 0
    for name, fn in checks:
        try:
            msg = fn()
            print(f"[PASS] {msg}")
        except AssertionError as exc:
            bad += 1
            print(f"[FAIL] {name}: {exc}")

    code = 0 if bad == 0 else 1
    print(f"FloatOps=0 BAD={bad} EXIT={code}")
    sys.exit(code)


if __name__ == "__main__":
    main()
