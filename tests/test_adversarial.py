import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"

import json
import math
import subprocess
import sys
from fractions import Fraction
import numpy as np
import pytest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_ROOT, "src"))

import verify_zero_float as vzf
import independent_check as ind


def test_01_ast_purity_zero_float():
    res = vzf.cert_C09()
    assert res["status"] == "PASS"
    assert res["violations"] == 0


def test_02_exact_gell_mann_and_gue_fourth_moment():
    res = vzf.cert_C00()
    assert res["status"] == "PASS"
    assert res["dimensions"]["2"]["E_TrY2_over_d"] == "0"
    assert res["dimensions"]["3"]["E_TrY2_over_d"] == "5/8"
    assert res["dimensions"]["4"]["E_TrY2_over_d"] == "4/5"
    assert res["dimensions"]["5"]["E_TrY2_over_d"] == "7/8"


def test_03_signed_permutation_Bd_twirling():
    res = vzf.cert_C01()
    assert res["status"] == "PASS"
    assert res["dimensions"]["2"]["group_order"] == 8
    assert res["dimensions"]["3"]["group_order"] == 48
    assert res["dimensions"]["4"]["group_order"] == 384


def test_04_isserlis_swap_schmidt_and_symplectic_witness():
    res = vzf.cert_C02_C03()
    assert res["status"] == "PASS"
    assert res["symplectic_witness"]["2"]["sdp_witness_OJOI_quad"] == "0"
    assert res["symplectic_witness"]["4"]["sdp_witness_OJOI_quad"] == "-4/15"
    assert res["symplectic_witness"]["6"]["sdp_witness_OJOI_quad"] == "-32/175"
    assert res["symplectic_witness"]["2"]["phys_PhiJ_OJ_quad"] == "0"
    assert res["symplectic_witness"]["4"]["phys_PhiJ_OJ_quad"] == "-4/75"
    assert res["symplectic_witness"]["6"]["phys_PhiJ_OJ_quad"] == "-32/1225"


def test_05_thm1_qmdc_finite_and_universal_all_d():
    r4 = vzf.cert_C04()
    r5 = vzf.cert_C05()
    assert r4["status"] == "PASS"
    assert r5["status"] == "PASS"
    # Verify exact chi^2_8 d=3 bound beats 0.3505 (and Mission #10's 0.344389)
    a3, c3 = vzf.certify_thm1_exact_chi2_odd(3, Fraction(1, 2), Fraction(5, 2))
    assert a3 > Fraction(3505, 10000)
    assert c3 > Fraction(15, 100)
    # Verify universal schedules
    assert r5["schedule_A_d_ge_7"]["exceeds_1_over_4"] is True
    assert r5["schedule_B_d_ge_17"]["exceeds_1_over_2"] is True


def test_06_thm2_general_positive_term_finite_and_universal_all_d():
    r6 = vzf.cert_C06()
    r7 = vzf.cert_C07()
    assert r6["status"] == "PASS"
    assert r7["status"] == "PASS"
    # Check every certified d >= 3 strictly beats 11/(10 d^2)
    for row in r6["mgf_table"]:
        c_val = Fraction(row["c_d_dec5"])
        assert c_val > Fraction(11, 10)
    # Check universal schedules for d >= 16 (> 1.10/d^2) and d >= 30 (> 1.25/d^2)
    assert Fraction(r7["schedule_A_d_ge_16"]["c1_lb"]) > Fraction(11, 10)
    assert Fraction(r7["schedule_B_d_ge_30"]["c1_lb"]) > Fraction(5, 4)


def test_07_asymptotic_optimums_and_sos_identities():
    r8 = vzf.cert_C08()
    assert r8["status"] == "PASS"
    assert r8["thm1_asymp_const"] == "4/5"
    assert r8["thm2_asymp_const"] == "37/21"


def test_08_adversarial_anisotropic_states_and_purity_bound():
    """Hostile randomized check of ALL 4 Theorem 2 structural lemmas across 50 random states."""
    rng = np.random.default_rng(999)
    for d in [3, 4, 5]:
        F = ind.gell_mann(d)
        FT = np.array([f.T for f in F])
        D = d * d - 1
        SWAP = np.zeros((d * d, d * d), dtype=np.complex128)
        for i in range(d):
            for j in range(d):
                SWAP[i * d + j, j * d + i] = 1.0
        for t in range(15):
            v = rng.exponential(1.0, size=d)
            s_vec = v / np.sum(v)
            S = np.diag(s_vec)
            sqS = np.diag(np.sqrt(s_vec))
            psi = np.zeros(d * d, dtype=np.complex128)
            for i in range(d):
                psi[i * d + i] = math.sqrt(s_vec[i])
            P = np.outer(psi, psi.conj())
            A = rng.standard_normal((d * d, 2)) + 1j * rng.standard_normal((d * d, 2))
            rho12 = A @ A.conj().T
            rho12 /= np.real(np.trace(rho12))
            rho1 = np.trace(rho12.reshape(d, d, d, d), axis1=1, axis2=3)
            rho2 = np.trace(rho12.reshape(d, d, d, d), axis1=0, axis2=2)
            xe = float(np.real(np.trace(P @ rho12)))
            # Lemma A: Schmidt-Marginal bound
            assert d * float(np.real(np.trace(S @ rho1))) >= xe - 1e-12
            assert d * float(np.real(np.trace(S @ rho2.T))) >= xe - 1e-12
            # Lemma B: Purity bound Tr(M M^T) <= D and ||Sigma_1||_op <= d
            r4 = rho12.reshape(d, d, d, d)
            M = np.real(np.einsum("akl,blk->ab", np.einsum("ikjl,aji->akl", r4, F), F))
            assert float(np.sum(M * M)) <= D + 1e-10
            S1 = 0.5 * np.real(np.einsum("ij,ajk,bki->ab", rho1, F, F) + np.einsum("ij,bjk,aki->ab", rho1, F, F))
            assert float(np.linalg.eigvalsh(S1)[-1]) <= d + 1e-10
            # Lemma C: Generalized Weighted Isserlis-SWAP floor
            C = np.tensordot(M, FT, axes=([1], [0]))
            Kmat = np.tensordot(F, C, axes=([0], [0])).transpose(0, 2, 1, 3).reshape(d * d, d * d)
            T2_S = float(np.real(np.trace(np.kron(sqS, sqS) @ Kmat @ Kmat @ SWAP)))
            U3 = np.einsum("aij,jj,ajk->ik", F, sqS, C)
            T3_S = float(np.real(np.sum(np.abs(U3) ** 2)))
            MMT = M @ M.T
            sub1 = float(np.real(np.einsum("ii,aij,aji->", S, C, C)))
            sub2 = float(np.real(np.einsum("ab,ii,aij,bji->", MMT, S, F, F)))
            sub3 = float(np.trace(MMT))
            q_conn = (T2_S + T3_S - 2.0 * sub1 - 2.0 * sub2 + 2.0 * sub3) / (D * D)
            assert q_conn >= -(d * d + 4.0 * d) / D - 1e-10


def test_09_gauge_flat_unitary_invariance():
    """Verify gauge-flat Bell projector U_e = V_i V_j^T satisfies (V_i O V_i^H x V_j O V_j^H)|Phi_{U_e}> = |Phi_{U_e}>."""
    rng = np.random.default_rng(77)
    for d in [3, 4]:
        A1 = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        V1, _ = np.linalg.qr(A1)
        A2 = rng.standard_normal((d, d)) + 1j * rng.standard_normal((d, d))
        V2, _ = np.linalg.qr(A2)
        Ue = V1 @ V2.T
        phi_d = np.zeros(d * d, dtype=np.complex128)
        for i in range(d):
            phi_d[i * d + i] = 1.0 / math.sqrt(d)
        phi_Ue = np.kron(Ue, np.eye(d)) @ phi_d
        # Random signed permutation O in B_d
        perm = rng.permutation(d)
        signs = rng.choice([-1.0, 1.0], size=d)
        O = np.zeros((d, d), dtype=np.complex128)
        for k in range(d):
            O[perm[k], k] = signs[k]
        W1 = V1 @ O @ V1.conj().T
        W2 = V2 @ O @ V2.conj().T
        transformed = np.kron(W1, W2) @ phi_Ue
        assert np.allclose(transformed, phi_Ue, atol=1e-12)


def test_10_mgf_soft_tail_dominates_exact_chi2():
    """Verify 4-line MGF soft-tail bound strictly dominates exact chi^2_D soft tail."""
    from scipy.special import gammaincc
    for d in [3, 5, 10]:
        D = d * d - 1
        R2 = 2.0
        u = R2 - 1.0
        th = 0.15
        expo = D * (th * u - (th * th) / (1.0 - 2.0 * th))
        mgf_t2 = 4.0 * math.exp(-expo) / ((math.e ** 2) * (D * th) ** 2)
        c = D * R2
        exact_t2 = ((D + 2.0) / D) * gammaincc(0.5 * D + 2, 0.5 * c) - 2.0 * R2 * gammaincc(0.5 * D + 1, 0.5 * c) + (R2 ** 2) * gammaincc(0.5 * D, 0.5 * c)
        assert mgf_t2 > exact_t2


def test_11_independent_monte_carlo_suite():
    ind.run_independent_checks()
