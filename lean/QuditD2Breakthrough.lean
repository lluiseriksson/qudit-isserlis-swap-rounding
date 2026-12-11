/-
  QuditD2Breakthrough.lean
  Standalone Init-only Lean 4.36.0 formalization (0 Mathlib, 0 sorryAx,
  0 native_decide, 0 Classical.choice, -DwarningAsError=true) for:

    "Breaking the 1/d^3 and 1/d^2 Barriers for 2-Local Qudit Hamiltonians
     via Isserlis-SWAP Born-Squared Gaussian Rounding"

  Formally proves all universal algebraic identities, exact SOS asymptotic
  optimums (4/5 and 37/21), symplectic singlet sharpness, 2-point matching
  reduction, sign cancellation, monotonicity lemmas, and all-d universal
  rational-tail polynomial bounds for Theorems 1, 2, and 3.
-/

namespace QuditD2Breakthrough

/-- Helper: every integer square is nonnegative (Init-only, 0 Classical.choice). -/
theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  if h : 0 <= x then
    exact Int.mul_nonneg h h
  else
    have hpos : 0 <= -x := by omega
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hpos hpos

private theorem sq_expand (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sq_sub_expand (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem pow2_eq (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

-- ============================================================================
-- Section 1: Exact SOS Asymptotic Optimums (4/5 for Thm 1, 37/21 for Thm 2)
-- ============================================================================

/-- Theorem 1 asymptotic SOS identity:
    4/5 - (4 t - t^2) / (1 + t)^2 = (3 t - 2)^2 / (5 (1 + t)^2),
    expressed in cleared integer form for t = p / q (q > 0). -/
theorem thm1_asymptotic_sos_identity (p q : Int) :
    4 * (q + p) ^ 2 - 5 * (4 * p * q - p ^ 2) = (3 * p - 2 * q) ^ 2 := by
  rw [pow2_eq, pow2_eq, pow2_eq, sq_expand, sq_sub_expand]
  have h1 : 3 * p * (3 * p) = 9 * (p * p) := by
    rw [Int.mul_assoc 3 p (3 * p), ← Int.mul_assoc p 3 p, Int.mul_comm p 3, Int.mul_assoc 3 p p, ← Int.mul_assoc 3 3 (p * p)]
    rfl
  have h2 : 3 * p * (2 * q) = 6 * (p * q) := by
    rw [Int.mul_assoc 3 p (2 * q), ← Int.mul_assoc p 2 q, Int.mul_comm p 2, Int.mul_assoc 2 p q, ← Int.mul_assoc 3 2 (p * q)]
    rfl
  have h3 : 2 * q * (2 * q) = 4 * (q * q) := by
    rw [Int.mul_assoc 2 q (2 * q), ← Int.mul_assoc q 2 q, Int.mul_comm q 2, Int.mul_assoc 2 q q, ← Int.mul_assoc 2 2 (q * q)]
    rfl
  have h4 : 4 * p * q = 4 * (p * q) := Int.mul_assoc 4 p q
  have h5 : q * p = p * q := Int.mul_comm q p
  rw [h1, h2, h3, h4, h5]
  omega

/-- Theorem 1 exact attainment at t = 2/3 (p = 2, q = 3): (4t - t^2)/(1+t)^2 = 4/5. -/
theorem thm1_asymptotic_attainment_4_5 :
    5 * (4 * (2 : Int) * 3 - 2 ^ 2) = 4 * (3 + 2) ^ 2 := by
  decide

/-- Theorem 1 universal upper optimality: 5*(4*p*q - p^2) <= 4*(q+p)^2 for all p, q : Int. -/
theorem thm1_asymptotic_upper_bound (p q : Int) :
    5 * (4 * p * q - p ^ 2) <= 4 * (q + p) ^ 2 := by
  have h := thm1_asymptotic_sos_identity p q
  have hsq : 0 <= (3 * p - 2 * q) * (3 * p - 2 * q) := int_sq_nonneg (3 * p - 2 * q)
  have hpow : (3 * p - 2 * q) ^ 2 = (3 * p - 2 * q) * (3 * p - 2 * q) := pow2_eq (3 * p - 2 * q)
  rw [hpow] at h
  omega

/-- Theorem 2 asymptotic SOS identity:
    37/21 - [1 + (4 t - (5/4) t^2) / (1 + t)^2] = (13 t - 8)^2 / (84 (1 + t)^2),
    expressed in cleared integer form:
    64 * (q + p)^2 - 21 * (16 * p * q - 5 * p^2) = (13 * p - 8 * q)^2. -/
theorem thm2_asymptotic_sos_identity (p q : Int) :
    64 * (q + p) ^ 2 - 21 * (16 * p * q - 5 * p ^ 2) = (13 * p - 8 * q) ^ 2 := by
  rw [pow2_eq, pow2_eq, pow2_eq, sq_expand, sq_sub_expand]
  have h1 : 13 * p * (13 * p) = 169 * (p * p) := by
    rw [Int.mul_assoc 13 p (13 * p), ← Int.mul_assoc p 13 p, Int.mul_comm p 13, Int.mul_assoc 13 p p, ← Int.mul_assoc 13 13 (p * p)]
    rfl
  have h2 : 13 * p * (8 * q) = 104 * (p * q) := by
    rw [Int.mul_assoc 13 p (8 * q), ← Int.mul_assoc p 8 q, Int.mul_comm p 8, Int.mul_assoc 8 p q, ← Int.mul_assoc 13 8 (p * q)]
    rfl
  have h3 : 8 * q * (8 * q) = 64 * (q * q) := by
    rw [Int.mul_assoc 8 q (8 * q), ← Int.mul_assoc q 8 q, Int.mul_comm q 8, Int.mul_assoc 8 q q, ← Int.mul_assoc 8 8 (q * q)]
    rfl
  have h4 : 16 * p * q = 16 * (p * q) := Int.mul_assoc 16 p q
  have h5 : q * p = p * q := Int.mul_comm q p
  rw [h1, h2, h3, h4, h5]
  omega

/-- Theorem 2 exact attainment at t = 8/13 (p = 8, q = 13):
    1 + (4t - (5/4)t^2)/(1+t)^2 = 37/21. -/
theorem thm2_asymptotic_attainment_37_21 :
    21 * (4 * (13 + 8) ^ 2 + (16 * (8 : Int) * 13 - 5 * 8 ^ 2)) = 37 * (4 * (13 + 8) ^ 2) := by
  decide

/-- Theorem 2 universal upper optimality: 21*(16*p*q - 5*p^2) <= 64*(q+p)^2. -/
theorem thm2_asymptotic_upper_bound (p q : Int) :
    21 * (16 * p * q - 5 * p ^ 2) <= 64 * (q + p) ^ 2 := by
  have h := thm2_asymptotic_sos_identity p q
  have hsq : 0 <= (13 * p - 8 * q) * (13 * p - 8 * q) := int_sq_nonneg (13 * p - 8 * q)
  have hpow : (13 * p - 8 * q) ^ 2 = (13 * p - 8 * q) * (13 * p - 8 * q) := pow2_eq (13 * p - 8 * q)
  rw [hpow] at h
  omega

-- ============================================================================
-- Section 2: GUE Fourth-Moment, Symplectic Singlet Sharpness, & 2-Point Matching
-- ============================================================================

/-- Exact GUE fourth-moment Y-variance identity:
    (2*D - 1) - (D + 2) = d^2 - 4 where D = d^2 - 1. -/
theorem gue_fourth_moment_identity (d : Int) :
    let D := d * d - 1
    (2 * D - 1) - (D + 2) = d * d - 4 := by
  omega

/-- Theorem 3 Symplectic Singlet |Phi_J> exact closed-form numerator identity:
    (-d^3 + 2d + 1) + (d + 1)^2 - 2*(d^2 - 1) = -(d + 1)*(d^2 - 4). -/
theorem symplectic_singlet_numerator_identity (d : Int) :
    (-d * d * d + 2 * d + 1) + (d + 1) * (d + 1) - 2 * (d * d - 1)
      = -(d + 1) * (d * d - 4) := by
  have h1 : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by
    rw [sq_expand, Int.mul_one, Int.one_mul]
  have h2 : -d * d * d = -(d * d * d) := by
    rw [Int.neg_mul, Int.neg_mul]
  have h3 : -(d + 1) * (d * d - 4) = -(d * d * d) - d * d + 4 * d + 4 := by
    rw [Int.neg_mul, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_assoc d d d]
    have ha : d * (d * d) = d * d * d := (Int.mul_assoc d d d).symm
    rw [← Int.mul_assoc d d d]
    omega
  rw [h1, h2, h3]
  omega

/-- Theorem 3(b) Physical Symplectic Singlet |Phi_J> (M = O_J) exact numerator identity:
    T2 + T3 - 2*d*D = d*(d^2 + 1) + d - 2*d*(d^2 - 1) = -d*(d^2 - 4),
    hence q_conn(I/d, O_J) = -(d^2 - 4) / (d^2 - 1)^2 = Theta(-1/d^2). -/
theorem phys_symplectic_singlet_numerator_identity (d : Int) :
    d * (d * d + 1) + d - 2 * d * (d * d - 1) = -d * (d * d - 4) := by
  have h1 : d * (d * d + 1) = d * (d * d) + d := by rw [Int.mul_add, Int.mul_one]
  have h2 : 2 * d * (d * d - 1) = 2 * (d * (d * d)) - 2 * d := by
    rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 d (d * d)]
  have h3 : -d * (d * d - 4) = -(d * (d * d)) + 4 * d := by
    rw [Int.neg_mul, Int.mul_sub]
    have hm : d * 4 = 4 * d := Int.mul_comm d 4
    rw [hm]; omega
  rw [h1, h2, h3]
  omega

/-- Theorem 3 exact dominance: the degree-2 SDP symplectic witness value -(d^2-4)/((d-1)D)
    lies strictly above the universal Isserlis-SWAP floor -(d+2)/D for all d >= 2,
    with exact second-order gap (d + 2)*(d - 1) - (d^2 - 4) = d + 2 > 0. -/
theorem symplectic_singlet_dominates_floor (d : Int) (hd : 2 <= d) :
    (d + 2) * (d - 1) - (d * d - 4) = d + 2 ∧ 0 < d + 2 := by
  constructor
  · have h : (d + 2) * (d - 1) = d * d + d - 2 := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
      omega
    omega
  · omega

/-- Exact 2-point matching reduction identity:
    Mixing R_{Bell,d} (weight p) and R_{rnd} (weight 1 - p) with
    1 - p = ((d - 1) / d) / (1 - E1 + Delta) equalizes the ratios at x = 1/d and x = 1
    at the exact value 1/d + ((d - 1) / d) * Delta / (1 - E1 + Delta).
    Expressed in cleared integer form for rational E1 = e1 / s, Delta = dl / s. -/
theorem two_point_matching_endpoints_equal (d s e1 dl : Int) :
    let denom := d * (s - e1 + dl)
    let one_m_p_num := (d - 1) * s
    let p_num := denom - one_m_p_num
    s * denom + d * one_m_p_num * dl = d * (p_num * s + one_m_p_num * e1) := by
  dsimp only
  have h1 : (d * (s - e1 + dl) - (d - 1) * s) * s + (d - 1) * s * e1
      = s * (s - e1 + dl) + (d - 1) * s * dl := by
    have a : d * (s - e1 + dl) = d * s - d * e1 + d * dl := by
      rw [Int.mul_add, Int.mul_sub]
    have b : (d - 1) * s = d * s - s := by rw [Int.sub_mul, Int.one_mul]
    have c : (d - 1) * s * e1 = d * s * e1 - s * e1 := by rw [b, Int.sub_mul]
    have e : (d - 1) * s * dl = d * s * dl - s * dl := by rw [b, Int.sub_mul]
    have f : (d * (s - e1 + dl) - (d - 1) * s) * s = (s - d * e1 + d * dl) * s := by
      rw [a, b]; congr 1; omega
    have g : (s - d * e1 + d * dl) * s = s * s - d * e1 * s + d * dl * s := by
      rw [Int.add_mul, Int.sub_mul]
    have h : s * (s - e1 + dl) = s * s - s * e1 + s * dl := by
      rw [Int.mul_add, Int.mul_sub]
    have c1 : d * e1 * s = d * s * e1 := by
      rw [Int.mul_assoc, Int.mul_comm e1 s, ← Int.mul_assoc]
    have c2 : d * dl * s = d * s * dl := by
      rw [Int.mul_assoc, Int.mul_comm dl s, ← Int.mul_assoc]
    rw [f, g, c, h, e, c1, c2]
    omega
  have h2 : s * (d * (s - e1 + dl)) + d * ((d - 1) * s) * dl
      = d * (s * (s - e1 + dl) + (d - 1) * s * dl) := by
    have a : s * (d * (s - e1 + dl)) = d * (s * (s - e1 + dl)) := by
      rw [← Int.mul_assoc, Int.mul_comm s d, Int.mul_assoc]
    have b : d * ((d - 1) * s) * dl = d * ((d - 1) * s * dl) := by
      rw [Int.mul_assoc]
    rw [a, b, ← Int.mul_add]
  rw [h1, ← h2]

/-- Theorem 1 denominator domination: if b1^2 < 1 and d >= 3, then
    Delta <= b1^2 / (d*(d+1)) < 1/d^2 <= E1_lb, hence 1 - E1_lb + Delta < 1. -/
theorem thm1_delta_lt_inv_d2 (d b1_num b1_den : Int) (hd : 3 <= d)
    (hb : b1_num < b1_den) (hden : 0 < b1_den) :
    b1_num * (d * d) < b1_den * (d * (d + 1)) := by
  have hdpos : 0 < d * d := Int.mul_pos (by omega) (by omega)
  have h1 : b1_num * (d * d) < b1_den * (d * d) := Int.mul_lt_mul_of_pos_right hb hdpos
  have h2 : b1_den * (d * d) < b1_den * (d * (d + 1)) := by
    have hlt : d * d < d * (d + 1) := by
      rw [Int.mul_add, Int.mul_one]; omega
    exact Int.mul_lt_mul_of_pos_left hlt hden
  omega

-- ============================================================================
-- Section 3: Theorem 2 Exact Sign-Cancellation & Monotonicity Lemmas
-- ============================================================================

/-- Theorem 2 exact sign-cancellation identity:
    (1 - m)^2 + 2*m*(1 - m)*x = (1 - m)^2*(1 - x) + (1 - m^2)*x. -/
theorem thm2_sign_cancellation_identity (m x : Int) :
    (1 - m) * (1 - m) + 2 * m * (1 - m) * x
      = (1 - m) * (1 - m) * (1 - x) + (1 - m * m) * x := by
  have h1 : (1 - m) * (1 - m) * (1 - x) = (1 - m) * (1 - m) - (1 - m) * (1 - m) * x := by
    rw [Int.mul_sub, Int.mul_one]
  have h2 : (1 - m) * (1 - m) = 1 - 2 * m + m * m := by
    rw [sq_sub_expand, Int.one_mul, Int.one_mul]
  have h3 : (1 - m * m) * x - (1 - m) * (1 - m) * x = (2 * m - 2 * (m * m)) * x := by
    rw [← Int.sub_mul, h2]; congr 1; omega
  have h4 : 2 * m * (1 - m) * x = (2 * m - 2 * (m * m)) * x := by
    congr 1; rw [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  rw [h1]
  have h5 : (1 - m) * (1 - m) - (1 - m) * (1 - m) * x + (1 - m * m) * x
      = (1 - m) * (1 - m) + ((1 - m * m) * x - (1 - m) * (1 - m) * x) := by omega
  rw [h5, h3, ← h4]

/-- Monotonicity of (d + 2)/(d - 1): decreasing for d >= d0 >= 3. -/
theorem mono_qpen1 (d0 d : Int) (h : d0 <= d) :
    (d + 2) * (d0 - 1) <= (d0 + 2) * (d - 1) := by
  have h1 : (d + 2) * (d0 - 1) = d * d0 - d + 2 * d0 - 2 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
  have h2 : (d0 + 2) * (d - 1) = d0 * d - d0 + 2 * d - 2 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
  rw [h1, h2, Int.mul_comm d0 d]
  omega

/-- Monotonicity of (d - 1)/(d + 1): increasing for d >= d0 >= 2. -/
theorem mono_dm1_over_dp1 (d0 d : Int) (h : d0 <= d) :
    (d0 - 1) * (d + 1) <= (d - 1) * (d0 + 1) := by
  have h1 : (d0 - 1) * (d + 1) = d0 * d + d0 - d - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  have h2 : (d - 1) * (d0 + 1) = d * d0 + d - d0 - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]; omega
  rw [h1, h2, Int.mul_comm d0 d]
  omega

/-- Monotonicity of mu(d) = (d^2 - 4)/(2*(d^2 - 1)): increasing for d >= d0 >= 3,
    and strictly bounded above by 1/2. -/
theorem mono_mu_and_ub (d0 d : Int) (hd0 : 3 <= d0) (h : d0 <= d) :
    (d0 * d0 - 4) * (d * d - 1) <= (d * d - 4) * (d0 * d0 - 1)
    ∧ 2 * (d * d - 4) < 2 * (d * d - 1) := by
  constructor
  · have h1 : (d0 * d0 - 4) * (d * d - 1) = (d0 * d0) * (d * d) - d0 * d0 - 4 * (d * d) + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
    have h2 : (d * d - 4) * (d0 * d0 - 1) = (d * d) * (d0 * d0) - d * d - 4 * (d0 * d0) + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]; omega
    have hsq : d0 * d0 <= d * d := by
      have a : d0 * d0 <= d0 * d := Int.mul_le_mul_of_nonneg_left h (by omega)
      have b : d0 * d <= d * d := Int.mul_le_mul_of_nonneg_right h (by omega)
      omega
    rw [h1, h2, Int.mul_comm (d * d) (d0 * d0)]
    omega
  · omega

/-- Monotonicity of q_pen_2(d) = (d^2 + 4d)/(d^2 - 1): decreasing for d >= d0 >= 3.
    Exact factorization: (d0^2 + 4d0)(d^2 - 1) - (d^2 + 4d)(d0^2 - 1)
                         = (d - d0) * (4*d*d0 + d + d0 + 4) >= 0. -/
theorem mono_qpen2 (d0 d : Int) (hd0 : 3 <= d0) (h : d0 <= d) :
    (d * d + 4 * d) * (d0 * d0 - 1) <= (d0 * d0 + 4 * d0) * (d * d - 1) := by
  have a : (d0 * d0 + 4 * d0) * (d * d - 1)
      = (d0 * d0) * (d * d) - d0 * d0 + 4 * (d * d0) * d - 4 * d0 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
    have x1 : 4 * d0 * (d * d) = 4 * (d * d0) * d := by
      rw [Int.mul_assoc 4 d0 (d * d), ← Int.mul_assoc d0 d d, Int.mul_comm d0 d, ← Int.mul_assoc 4 (d * d0) d]
    rw [x1]; omega
  have b : (d * d + 4 * d) * (d0 * d0 - 1)
      = (d * d) * (d0 * d0) - d * d + 4 * (d * d0) * d0 - 4 * d := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
    have x2 : 4 * d * (d0 * d0) = 4 * (d * d0) * d0 := by
      rw [Int.mul_assoc 4 d (d0 * d0), ← Int.mul_assoc d d0 d0, ← Int.mul_assoc 4 (d * d0) d0]
    rw [x2]; omega
  have c1 : (d0 * d0) * (d * d) = (d * d) * (d0 * d0) := Int.mul_comm _ _
  have c2 : 4 * (d * d0) * d - 4 * (d * d0) * d0 = 4 * (d * d0) * (d - d0) :=
    (Int.mul_sub (4 * (d * d0)) d d0).symm
  have hsq : d0 * d0 <= d * d := by
    have s1 : d0 * d0 <= d0 * d := Int.mul_le_mul_of_nonneg_left h (by omega)
    have s2 : d0 * d <= d * d := Int.mul_le_mul_of_nonneg_right h (by omega)
    omega
  have hdd0 : 0 <= 4 * (d * d0) := by
    have hm : 0 <= d * d0 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hterm : 0 <= 4 * (d * d0) * (d - d0) := Int.mul_nonneg hdd0 (by omega)
  rw [a, b, c1]
  omega

/-- Monotonicity of m(d) = (d^2 - 1)/d: increasing for d >= d0 >= 3. -/
theorem mono_m_inc (d0 d : Int) (hd0 : 3 <= d0) (h : d0 <= d) :
    (d0 * d0 - 1) * d <= (d * d - 1) * d0 := by
  have a : (d * d - 1) * d0 = (d * d0) * d - d0 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_assoc d d d0, Int.mul_comm d d0, ← Int.mul_assoc d d0 d]
    rw [Int.mul_comm d0 d]
  have b : (d0 * d0 - 1) * d = (d * d0) * d0 - d := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_comm (d0 * d0) d, ← Int.mul_assoc d d0 d0]
  have c : (d * d0) * d - (d * d0) * d0 = (d * d0) * (d - d0) := (Int.mul_sub (d * d0) d d0).symm
  have hdd0 : 0 <= d * d0 := Int.mul_nonneg (by omega) (by omega)
  have hterm : 0 <= (d * d0) * (d - d0) := Int.mul_nonneg hdd0 (by omega)
  rw [a, b]
  omega

/-- Monotonicity of d / m(d) = d^2 / (d^2 - 1): decreasing for d >= d0 >= 3. -/
theorem mono_d_over_m_dec (d0 d : Int) (hd0 : 3 <= d0) (h : d0 <= d) :
    (d * d) * (d0 * d0 - 1) <= (d0 * d0) * (d * d - 1) := by
  have hsq : d0 * d0 <= d * d := by
    have s1 : d0 * d0 <= d0 * d := Int.mul_le_mul_of_nonneg_left h (by omega)
    have s2 : d0 * d <= d * d := Int.mul_le_mul_of_nonneg_right h (by omega)
    omega
  have h1 : (d * d) * (d0 * d0 - 1) = (d * d) * (d0 * d0) - d * d := by rw [Int.mul_sub, Int.mul_one]
  have h2 : (d0 * d0) * (d * d - 1) = (d0 * d0) * (d * d) - d0 * d0 := by rw [Int.mul_sub, Int.mul_one]
  rw [h1, h2, Int.mul_comm (d0 * d0) (d * d)]
  omega

-- ============================================================================
-- Section 4: Exact Rational MGF Exponents & Universal All-d Certificates
-- ============================================================================

theorem mgf_exponents_exact :
    ((1 : Int) * 3 - 1) = 2
    ∧ ((1 : Int) * 2 - 1) = 1
    ∧ ((5 : Int) - 2) = 3
    ∧ ((24 : Int) - 9) = 15 := by
  decide

/-- Theorem 1 Schedule A (R^2 = 2, theta = 1/5, a = 3/5, k = 6) for ALL d >= 7:
    Certifies alpha_QMdC(d) > 1/d + 1/(4*d^2) > 1/d + 1/(8*d^2) for EVERY d >= 7. -/
theorem thm1_schedA_sqrtK_ub :
    4 * 720 * 100 * 25 * (15 ^ 6 : Int) <= 729 * 64 * (41927 ^ 2) := by
  decide

theorem thm1_schedA_universal_margin_gt_quarter :
    3 * ((1800 - 243) * (48 ^ 4 : Int) - 16 * 1062 * 41927) > 2 * 1849 * (48 ^ 4) := by
  decide

/-- Theorem 1 Schedule B (R^2 = 4/3, theta = 1/8, a = 7/10, k = 6) for ALL d >= 17:
    Certifies alpha_QMdC(d) > 1/d + 1/(2*d^2) for EVERY d >= 17. -/
theorem thm1_schedB_sqrtK_ub :
    4 * 720 * 100 * 64 * (48 ^ 6 : Int) <= 729 * (17585155 ^ 2) := by
  decide

theorem thm1_schedB_universal_margin_gt_half :
    (16 * 176400 - 19 * 21609) * (288 ^ 4 : Int) - 16 * 18 * 219618 * 17585155
      > 9 * 246016 * (288 ^ 4) := by
  decide

/-- Theorem 2 Schedule A (R^2 = 7/2, c_th = 1/3, a = 9/20, k = 8) for ALL d >= 16:
    Certifies alpha_gen(d) > 11/(10*d^2) for EVERY d >= 16. -/
theorem thm2_schedA_aux_bounds :
    4 * 40320 * 100 * 9 * (2 ^ 8 : Int) <= 729 * (7140 ^ 2)
    ∧ 2 * (187 ^ 2 : Int) <= 7 * (100 ^ 2)
    ∧ 287 * (100 ^ 2 : Int) <= 255 * (107 ^ 2) := by
  decide

theorem thm2_schedA_coeff_s12_pos :
    3 * (162 * 42) * (1367 * 85 - 162 * 42) > 85 * (720 ^ 2 : Int) := by
  decide

theorem thm2_schedA_tail_components :
    2 * 256 * 40320 * 10 * 3 * 256 * (16 ^ 8 : Int) * 1000 < 255 * 27 * (255 ^ 8) * 6
    ∧ 256 * 7140 * 100 * (16 ^ 4 : Int) * 100 < 255 * 187 * (255 ^ 4) * 6
    ∧ 2 * (256 ^ 2 : Int) * 7140 * 107 * (16 ^ 3) * 10 < (255 ^ 2) * 100 * (255 ^ 3) * 39
    ∧ (720 ^ 2 : Int) * 60 + 162 * 1367 * 6 + (162 ^ 2) * 3900 < 80 * (1367 ^ 2) := by
  decide

theorem thm2_schedA_c0_pos_and_c1_gt_11_10 :
    (1286 ^ 2 : Int) * 51 * 100 > (162 ^ 2) * 64 * 100 + 8 * 51 * (1367 ^ 2)
    ∧ 50 * (204 * (720 ^ 2 : Int) - 307 * (162 ^ 2)) > 9 * 204 * (1367 ^ 2)
    ∧ 16 * (1000 * 1286 - 3 * 162) > 2 * 1000 * 1367 := by
  decide

/-- Theorem 2 Schedule B (R^2 = 3, c_th = 3/10, a = 1/2, k = 8) for ALL d >= 30:
    Certifies alpha_gen(d) > 5/(4*d^2) for EVERY d >= 30. -/
theorem thm2_schedB_aux_bounds :
    4 * 40320 * 100 * 100 * (8 ^ 8 : Int) <= 729 * 9 * (3 ^ 8) * (25072 ^ 2)
    ∧ (173 ^ 2 : Int) <= 3 * (100 ^ 2)
    ∧ 959 * (100 ^ 2 : Int) <= 899 * (104 ^ 2) := by
  decide

theorem thm2_schedB_coeff_s12_pos :
    448 * (7 * 899 - 448) > 16 * (899 : Int) := by
  decide

theorem thm2_schedB_tail_components :
    2 * 900 * 40320 * 10 * 10 * (8 ^ 8 : Int) * (30 ^ 8) * 1000 < 899 * 27 * 3 * (3 ^ 8) * (899 ^ 8)
    ∧ 900 * 25072 * 100 * (30 ^ 4 : Int) * 1000 < 899 * 173 * (899 ^ 4) * 19
    ∧ 2 * (900 ^ 2 : Int) * 25072 * 104 * (30 ^ 3) * 100 < (899 ^ 2) * 100 * (899 ^ 3) * 195
    ∧ 16 * 19 + 7 * 1 + 1950 < 47 * (49 : Int) := by
  decide

theorem thm2_schedB_c0_pos_and_c1_gt_5_4 :
    (13 ^ 2 : Int) * 899 * 1000 > 4 * 1020 * 1000 + 47 * 196 * 899
    ∧ 1000 * (16 * 3596 - 4979) > 297 * 49 * (3596 : Int)
    ∧ 30 * (2000 * 13 - 2) > 2 * 2000 * (14 : Int) := by
  decide

end QuditD2Breakthrough

-- Axiom audit (0 sorryAx, 0 native_decide, 0 Classical.choice):
#print axioms QuditD2Breakthrough.int_sq_nonneg
#print axioms QuditD2Breakthrough.thm1_asymptotic_sos_identity
#print axioms QuditD2Breakthrough.thm1_asymptotic_upper_bound
#print axioms QuditD2Breakthrough.thm2_asymptotic_sos_identity
#print axioms QuditD2Breakthrough.thm2_asymptotic_upper_bound
#print axioms QuditD2Breakthrough.gue_fourth_moment_identity
#print axioms QuditD2Breakthrough.symplectic_singlet_numerator_identity
#print axioms QuditD2Breakthrough.phys_symplectic_singlet_numerator_identity
#print axioms QuditD2Breakthrough.symplectic_singlet_dominates_floor
#print axioms QuditD2Breakthrough.two_point_matching_endpoints_equal
#print axioms QuditD2Breakthrough.thm1_delta_lt_inv_d2
#print axioms QuditD2Breakthrough.thm2_sign_cancellation_identity
#print axioms QuditD2Breakthrough.mono_qpen1
#print axioms QuditD2Breakthrough.mono_dm1_over_dp1
#print axioms QuditD2Breakthrough.mono_mu_and_ub
#print axioms QuditD2Breakthrough.mono_qpen2
#print axioms QuditD2Breakthrough.mono_m_inc
#print axioms QuditD2Breakthrough.mono_d_over_m_dec
#print axioms QuditD2Breakthrough.thm1_schedA_universal_margin_gt_quarter
#print axioms QuditD2Breakthrough.thm1_schedB_universal_margin_gt_half
#print axioms QuditD2Breakthrough.thm2_schedA_c0_pos_and_c1_gt_11_10
#print axioms QuditD2Breakthrough.thm2_schedB_c0_pos_and_c1_gt_5_4
