import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Many-Body Propagation Inequalities and Purification-to-Commutator Identity

Formalizes three core analytic and algebraic ingredients of the many-body converse
Lieb–Robinson and velocity-scaling results:

1. `commutator_unitary_lower`: exact purification-to-commutator step showing that
   for any Hermitian `A`, unitary `V`, and unit vector `ψ`,
   `(Re ⟨ψ | A - Vᴴ A V | ψ⟩)² ≤ ‖(V A - A V) ψ‖₂²`.
2. `factorial_to_exponential`: converts any finite-order factorial propagation sum
   `∑_{j=m}^{N-1} aʲ / j!` into the exponential Lieb–Robinson tail
   `exp (-μ * m + a * exp μ)` for all `a ≥ 0`, `μ ≥ 0`.
3. `nonpositive_amplification`: proves `(sin (2 / m²))ᵐ * m^(2*(m+1)) ≥ m² > 1`
   for all `m ≥ 2`, the analytic core of the `O(log m / J)` non-positive local
   generator counterexample.
-/

namespace ManybodyConverse

open Real Matrix

/-- Exact purification-to-commutator inequality: for any complex matrix `A`,
unitary `V` (`Vᴴ * V = 1`), and vector `ψ` with `∑ i, ‖ψ i‖² = 1`,
`(Re (ψᴴ (A - Vᴴ A V) ψ))² ≤ ∑ i, ‖((V * A - A * V) *ᵥ ψ) i‖²`. -/
theorem commutator_unitary_lower {n : ℕ}
    (A V : Matrix (Fin n) (Fin n) ℂ) (hV : Vᴴ * V = 1)
    (ψ : Fin n → ℂ) (hψ : ∑ i : Fin n, ‖ψ i‖ ^ 2 = 1) :
    ((star ψ ⬝ᵥ ((A - Vᴴ * A * V) *ᵥ ψ)).re) ^ 2 ≤
      ∑ i : Fin n, ‖((V * A - A * V) *ᵥ ψ) i‖ ^ 2 := by
  have hid : A - Vᴴ * A * V = Vᴴ * (V * A - A * V) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Vᴴ V A, hV, Matrix.one_mul, Matrix.mul_assoc]
  set w : Fin n → ℂ := (V * A - A * V) *ᵥ ψ
  set u : Fin n → ℂ := V *ᵥ ψ
  have hinner : star ψ ⬝ᵥ ((A - Vᴴ * A * V) *ᵥ ψ) = star u ⬝ᵥ w := by
    rw [hid, ← Matrix.mulVec_mulVec, dotProduct_mulVec]
    simp only [u, w, vecMul_conjTranspose, star_star]
  have hu_norm : ∑ i : Fin n, ‖u i‖ ^ 2 = 1 := by
    have hdot : star u ⬝ᵥ u = star ψ ⬝ᵥ ψ := by
      simp only [u, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one]
    have hre := congrArg Complex.re hdot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
               Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre, hψ]
  rw [hinner]
  -- Apply Cauchy-Schwarz: |Re (uᴴ w)| ≤ ‖uᴴ w‖ ≤ √(∑‖u‖²) √(∑‖w‖²)
  have habs : |(star u ⬝ᵥ w).re| ≤ ∑ i : Fin n, ‖u i‖ * ‖w i‖ := by
    calc |(star u ⬝ᵥ w).re|
        ≤ ‖star u ⬝ᵥ w‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : Fin n, star (u i) * w i‖ := rfl
      _ ≤ ∑ i : Fin n, ‖star (u i) * w i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, ‖u i‖ * ‖w i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have hcs : (∑ i : Fin n, ‖u i‖ * ‖w i‖) ^ 2 ≤
      (∑ i : Fin n, ‖u i‖ ^ 2) * (∑ i : Fin n, ‖w i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖w i‖)
  rw [hu_norm, one_mul] at hcs
  calc ((star u ⬝ᵥ w).re) ^ 2
      = |(star u ⬝ᵥ w).re| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i : Fin n, ‖u i‖ * ‖w i‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ ≤ ∑ i : Fin n, ‖w i‖ ^ 2 := hcs

/-- Converts the factorial propagation tail `∑_{j=m}^{N-1} aʲ / j!` into the
exponential Lieb–Robinson bound `exp (-μ * m + a * exp μ)` for all `a ≥ 0, μ ≥ 0`. -/
theorem factorial_to_exponential (a μ : ℝ) (ha : 0 ≤ a) (hμ : 0 ≤ μ) (m N : ℕ) :
    (∑ j ∈ Finset.Ico m N, a ^ j / (Nat.factorial j : ℝ)) ≤
      exp (-(μ * (m : ℝ)) + a * exp μ) := by
  have hstep : ∀ j ∈ Finset.Ico m N,
      a ^ j / (Nat.factorial j : ℝ) ≤
        exp (-(μ * (m : ℝ))) * ((a * exp μ) ^ j / (Nat.factorial j : ℝ)) := by
    intro j hj
    have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
    have hfac : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hexp_le : (1 : ℝ) ≤ exp (-(μ * (m : ℝ))) * (exp μ) ^ j := by
      rw [← exp_natCast_mul, ← exp_add]
      exact Real.one_le_exp (by
        have hmj' : (m : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hmj
        nlinarith)
    have hterm : a ^ j ≤ exp (-(μ * (m : ℝ))) * (a * exp μ) ^ j := by
      rw [mul_pow]
      have ha_pow : 0 ≤ a ^ j := pow_nonneg ha j
      calc a ^ j = a ^ j * 1 := (mul_one _).symm
        _ ≤ a ^ j * (exp (-(μ * (m : ℝ))) * (exp μ) ^ j) :=
            mul_le_mul_of_nonneg_left hexp_le ha_pow
        _ = exp (-(μ * (m : ℝ))) * (a ^ j * (exp μ) ^ j) := by ring
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hterm hfac.le
  calc ∑ j ∈ Finset.Ico m N, a ^ j / (Nat.factorial j : ℝ)
      ≤ ∑ j ∈ Finset.Ico m N,
          exp (-(μ * (m : ℝ))) * ((a * exp μ) ^ j / (Nat.factorial j : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = exp (-(μ * (m : ℝ))) *
          ∑ j ∈ Finset.Ico m N, (a * exp μ) ^ j / (Nat.factorial j : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ exp (-(μ * (m : ℝ))) *
          ∑ j ∈ Finset.range N, (a * exp μ) ^ j / (Nat.factorial j : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          (fun j _ _ => by positivity)
    _ ≤ exp (-(μ * (m : ℝ))) * exp (a * exp μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        exact Real.sum_le_exp_of_nonneg (mul_nonneg ha (exp_pos μ).le) N
    _ = exp (-(μ * (m : ℝ)) + a * exp μ) := (exp_add _ _).symm

/-- Analytic amplification inequality for the `O(log m / J)` non-positive local
generator counterexample: for every integer `m ≥ 2`,
`(sin (2 / m²))ᵐ * m^(2*(m+1)) ≥ m² > 1`. -/
theorem nonpositive_amplification (m : ℕ) (hm : 2 ≤ m) :
    (m : ℝ) ^ 2 ≤ (sin (2 / (m : ℝ) ^ 2)) ^ m * (m : ℝ) ^ (2 * (m + 1)) ∧
    (1 : ℝ) < (sin (2 / (m : ℝ) ^ 2)) ^ m * (m : ℝ) ^ (2 * (m + 1)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  set u : ℝ := 2 / (m : ℝ) ^ 2
  have hu_pos : 0 < u := div_pos (by norm_num) (by positivity)
  have hu_le : u ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsin_gt : u - u ^ 3 / 6 < sin u := Real.sin_gt_sub_cube hu_pos
  have hsin_ge : 1 / (m : ℝ) ^ 2 ≤ sin u := by
    have hcube : u ^ 3 / 6 ≤ u / 2 := by
      have : u ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    have : u / 2 = 1 / (m : ℝ) ^ 2 := by simp [u]; ring
    linarith
  have hpow : (1 / (m : ℝ) ^ 2) ^ m ≤ (sin u) ^ m :=
    pow_le_pow_left₀ (by positivity) hsin_ge m
  have hmul : (1 / (m : ℝ) ^ 2) ^ m * (m : ℝ) ^ (2 * (m + 1)) = (m : ℝ) ^ 2 := by
    rw [one_div, inv_pow, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
    field_simp [hm_pos.ne']
  have hmain : (m : ℝ) ^ 2 ≤ (sin u) ^ m * (m : ℝ) ^ (2 * (m + 1)) := by
    calc (m : ℝ) ^ 2
        = (1 / (m : ℝ) ^ 2) ^ m * (m : ℝ) ^ (2 * (m + 1)) := hmul.symm
      _ ≤ (sin u) ^ m * (m : ℝ) ^ (2 * (m + 1)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
  exact ⟨hmain, by nlinarith⟩

end ManybodyConverse
