import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Multichannel Concavity, Geometric Mean, and Legendre Entropy Bounds

Formalizes the global tangent inequality for `log (sinh x)`, the joint multichannel
Jensen inequality, the geometric-mean and exponential decay bounds implied by the
multichannel `arsinh` inequality `(T)`, and the Legendre-optimized `arcosh` relative
entropy lower bound.
-/

namespace ManybodyConverse

open Real

/-- Global upper tangent inequality for `log (sinh x)` on `(0, ∞)`. -/
theorem logSinhTangent (x a : ℝ) (hx : 0 < x) (ha : 0 < a) :
    log (sinh x) ≤ log (sinh a) +
      (1 + 2 * exp (-2 * a) / (1 - exp (-2 * a))) * (x - a) := by
  have aux (y : ℝ) (hy : 0 < y) : 0 < 1 - exp (-2 * y) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have expr (y : ℝ) (hy : 0 < y) :
      log (sinh y) = y + log (1 - exp (-2 * y)) - log 2 := by
    have eq : sinh y = exp y * (1 - exp (-2 * y)) / 2 := by
      rw [sinh_eq, mul_sub, mul_one, ← exp_add, show y + -2 * y = -y by ring]
    rw [eq, log_div (mul_pos (exp_pos y) (aux y hy)).ne' (by norm_num),
      log_mul (exp_pos y).ne' (aux y hy).ne', log_exp]
  have h := log_le_sub_one_of_pos (div_pos (aux x hx) (aux a ha))
  rw [log_div (aux x hx).ne' (aux a ha).ne'] at h
  have m := mul_le_mul_of_nonneg_left (add_one_le_exp (-2 * x + 2 * a)) (exp_pos (-2 * a)).le
  rw [← exp_add, show -2 * a + (-2 * x + 2 * a) = -2 * x by ring] at m
  have q : (1 - exp (-2 * x)) / (1 - exp (-2 * a)) - 1 ≤
      2 * exp (-2 * a) / (1 - exp (-2 * a)) * (x - a) := by
    have pd := aux a ha
    rw [div_mul_eq_mul_div, div_sub_one pd.ne', div_le_div_iff_of_pos_right pd]
    linarith
  rw [expr x hx, expr a ha]
  linarith

/-- Joint multichannel logarithmic loss bound without requiring sorted channels. -/
theorem entropyBound {ι : Type*} (s : Finset ι) (x : ι → ℝ) (a : ℝ)
    (pos : ∀ i ∈ s, 0 < x i) (ha : 0 < a)
    (budget : ∑ i ∈ s, x i ≤ s.card * a) :
    ∑ i ∈ s, log (sinh (x i)) ≤ s.card * log (sinh a) := by
  have pd : 0 < 1 - exp (-2 * a) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have pn : 0 ≤ 1 + 2 * exp (-2 * a) / (1 - exp (-2 * a)) := by positivity
  have hh := Finset.sum_le_sum (s := s) (fun i hi => logSinhTangent (x i) a (pos i hi) ha)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
  exact hh.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pn (sub_nonpos.mpr budget)))

/-- Multichannel geometric-mean and exponential decay bounds implied by `(T)`:
if `∑ i ∈ s, arsinh (m i * sinh u) ≤ |s| * v` with `0 < m i`, `0 < u`, `0 < v`,
then `∏ i ∈ s, m i ≤ (sinh v / sinh u)^|s| ≤ exp (|s| * (-u + v))` when `v ≤ u`. -/
theorem multichannelGeomMean {ι : Type*} (s : Finset ι) (m : ι → ℝ) (u v : ℝ)
    (hm : ∀ i ∈ s, 0 < m i) (hu : 0 < u) (hv : 0 < v)
    (budget : ∑ i ∈ s, arsinh (m i * sinh u) ≤ s.card * v) :
    (∏ i ∈ s, m i) ≤ (sinh v / sinh u) ^ s.card ∧
    (v ≤ u → (∏ i ∈ s, m i) ≤ exp ((s.card : ℝ) * (-u + v))) := by
  have hsu : 0 < sinh u := sinh_pos_iff.mpr hu
  have hsv : 0 < sinh v := sinh_pos_iff.mpr hv
  have hxpos : ∀ i ∈ s, 0 < arsinh (m i * sinh u) := fun i hi =>
    (arsinh_pos_iff).mpr (mul_pos (hm i hi) hsu)
  have hsum := entropyBound s (fun i => arsinh (m i * sinh u)) v hxpos hv budget
  have hrewrite : ∑ i ∈ s, log (sinh (arsinh (m i * sinh u))) =
      (∑ i ∈ s, log (m i)) + s.card * log (sinh u) := by
    have h1 : ∀ i ∈ s, log (sinh (arsinh (m i * sinh u))) = log (m i) + log (sinh u) := by
      intro i hi
      rw [sinh_arsinh, log_mul (hm i hi).ne' hsu.ne']
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite] at hsum
  have hlog : ∑ i ∈ s, log (m i) ≤ s.card * log (sinh v / sinh u) := by
    rw [log_div hsv.ne' hsu.ne', mul_sub]
    linarith
  have hprod_pos : 0 < ∏ i ∈ s, m i := Finset.prod_pos hm
  have hlog_prod : log (∏ i ∈ s, m i) = ∑ i ∈ s, log (m i) :=
    log_prod (fun i hi => (hm i hi).ne')
  have hmain : (∏ i ∈ s, m i) ≤ (sinh v / sinh u) ^ s.card := by
    have hratio : 0 < sinh v / sinh u := div_pos hsv hsu
    rw [← exp_log hprod_pos, hlog_prod]
    calc exp (∑ i ∈ s, log (m i))
        ≤ exp ((s.card : ℝ) * log (sinh v / sinh u)) := exp_le_exp.mpr hlog
      _ = (sinh v / sinh u) ^ s.card := by
          rw [exp_natCast_mul, exp_log hratio]
  refine ⟨hmain, fun hvu => ?_⟩
  have hratio_exp : sinh v / sinh u ≤ exp (-u + v) := by
    rw [div_le_iff₀ hsu]
    have haux : exp (-2 * u) ≤ exp (-2 * v) := exp_le_exp.mpr (by linarith)
    have h1 : sinh v = (exp v - exp (-v)) / 2 := sinh_eq v
    have h2 : sinh u = (exp u - exp (-u)) / 2 := sinh_eq u
    rw [h1, h2]
    have he1 : exp (-u + v) * exp u = exp v := by rw [← exp_add]; congr 1; ring
    have he2 : exp (-u + v) * exp (-u) = exp (-2 * u + v) := by rw [← exp_add]; congr 1; ring
    have he3 : exp (-2 * u + v) ≤ exp (-v) := exp_le_exp.mpr (by linarith)
    linarith
  calc ∏ i ∈ s, m i
      ≤ (sinh v / sinh u) ^ s.card := hmain
    _ ≤ (exp (-u + v)) ^ s.card :=
        pow_le_pow_left₀ (div_nonneg hsv.le hsu.le) hratio_exp s.card
    _ = exp ((s.card : ℝ) * (-u + v)) := by rw [← exp_natCast_mul]

/-- Exact Legendre optimization of `k * μ - Q * sinh μ` for `k > Q > 0`:
evaluating at `μ₀ = log (k / Q + √((k / Q)² - 1)) > 0` gives
`k * μ₀ - Q * sinh μ₀ = k * log (k / Q + √((k / Q)² - 1)) - √(k² - Q²) > 0`. -/
theorem multichannelArCoshGap (k Q : ℝ) (hQ : 0 < Q) (hk : Q < k) :
    let r := k / Q
    let μ₀ := log (r + √(r ^ 2 - 1))
    0 < μ₀ ∧
    k * μ₀ - Q * sinh μ₀ = k * μ₀ - √(k ^ 2 - Q ^ 2) ∧
    0 < k * μ₀ - √(k ^ 2 - Q ^ 2) := by
  dsimp only
  set r := k / Q with hr_def
  have hr1 : 1 < r := (one_lt_div hQ).mpr hk
  have hr2 : 0 < r ^ 2 - 1 := by nlinarith
  have hsq : 0 < √(r ^ 2 - 1) := sqrt_pos.mpr hr2
  have harg1 : 1 < r + √(r ^ 2 - 1) := by linarith
  have harg0 : 0 < r + √(r ^ 2 - 1) := by linarith
  set μ₀ := log (r + √(r ^ 2 - 1)) with hμ₀_def
  have hμ0 : 0 < μ₀ := log_pos harg1
  have hrecip : (r + √(r ^ 2 - 1))⁻¹ = r - √(r ^ 2 - 1) := by
    apply inv_eq_of_mul_eq_one_right
    have hsq_eq : √(r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := sq_sqrt hr2.le
    nlinarith
  have hsinh : sinh μ₀ = √(r ^ 2 - 1) := by
    rw [hμ₀_def, sinh_eq, exp_neg, exp_log harg0, hrecip]
    ring
  have hQsinh : Q * sinh μ₀ = √(k ^ 2 - Q ^ 2) := by
    have hrad : Q ^ 2 * (r ^ 2 - 1) = k ^ 2 - Q ^ 2 := by
      rw [hr_def]
      field_simp [hQ.ne']
    calc Q * sinh μ₀ = √(Q ^ 2) * √(r ^ 2 - 1) := by rw [sqrt_sq hQ.le, hsinh]
      _ = √(Q ^ 2 * (r ^ 2 - 1)) := (sqrt_mul (sq_nonneg Q) _).symm
      _ = √(k ^ 2 - Q ^ 2) := by rw [hrad]
  have hpos_gap : 0 < k * μ₀ - √(k ^ 2 - Q ^ 2) := by
    rw [← hQsinh]
    have hcosh : cosh μ₀ = r := by
      rw [hμ₀_def, cosh_eq, exp_neg, exp_log harg0, hrecip]
      ring
    have hstrict : StrictMonoOn (fun y => y * cosh y - sinh y) (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (continuous_id.mul continuous_cosh).sub continuous_sinh |>.continuousOn
      · intro y hy
        rw [interior_Ici] at hy
        have hy0 : 0 < y := hy
        have hd : HasDerivAt (fun y => y * cosh y - sinh y) (1 * cosh y + y * sinh y - cosh y) y :=
          ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
        rw [hd.deriv]
        have hsy : 0 < sinh y := sinh_pos_iff.mpr hy0
        nlinarith
    have hgt := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hμ0.le) hμ0
    simp only [zero_mul, sinh_zero, sub_zero] at hgt
    have hkr : k = Q * r := by rw [hr_def]; field_simp [hQ.ne']
    have hfac : k * μ₀ - Q * sinh μ₀ = Q * (μ₀ * cosh μ₀ - sinh μ₀) := by
      rw [hkr, hcosh]; ring
    rw [hfac]
    exact mul_pos hQ hgt
  exact ⟨hμ0, by rw [hQsinh], hpos_gap⟩

end ManybodyConverse
