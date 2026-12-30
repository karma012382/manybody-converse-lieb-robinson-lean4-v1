import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spectral Support and Two-Plane CS Compression Identities

Formalizes the finite-spectrum Ky Fan variational upper bound (with exact equality
characterization) and the exact characteristic polynomial and `arsinh` singular-value
identities for the compressed $2 \times 2$ CS principal-angle block
$W = \begin{pmatrix} h m & c \\ -c & m / h \end{pmatrix}$.
-/

namespace ManybodyConverse

open Real

/-- Single-coordinate variational bound for a spectral weight `x ∈ [0, 1]` with
exact characterization of equality. -/
theorem slot (a x : ℝ) (h : 0 ≤ x) (h' : x ≤ 1) :
    a * x ≤ max a 0 ∧ (a * x = max a 0 ↔ (0 < a → x = 1) ∧ (a < 0 → x = 0)) := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · rw [max_eq_right hn.le]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hn.le h, fun he =>
      ⟨fun hh => (hh.asymm hn).elim, fun _ => (mul_eq_zero.mp he).resolve_left hn.ne⟩,
      fun he => by rw [he.2 hn, mul_zero]⟩
  · simp [hz]
  · rw [max_eq_left hp.le]
    refine ⟨by nlinarith, fun he => ⟨fun _ => ?_, fun hh => (hh.asymm hp).elim⟩,
      fun he => by rw [he.1 hp, mul_one]⟩
    exact mul_left_cancel₀ hp.ne' (by simpa using he : a * x = a * 1)

/-- Finite-spectrum Ky Fan variational upper bound with exact equality characterization
at threshold `τ` and trace mass `q`. -/
theorem support {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (τ q : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) (mass : ∑ i ∈ s, x i = q) :
    (∑ i ∈ s, a i * x i) ≤ τ * q + ∑ i ∈ s, max (a i - τ) 0 ∧
    ((∑ i ∈ s, a i * x i) = τ * q + ∑ i ∈ s, max (a i - τ) 0 ↔
      ∀ i ∈ s, (0 < a i - τ → x i = 1) ∧ (a i - τ < 0 → x i = 0)) := by
  have h (i) (hi : i ∈ s) := slot (a i - τ) (x i) (hx i hi).1 (hx i hi).2
  have split : (∑ i ∈ s, a i * x i) = τ * q + ∑ i ∈ s, (a i - τ) * x i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mass]
    ring
  rw [split, add_le_add_iff_left, add_right_inj]
  refine ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun i hi => (h i hi).1)]
  exact forall_congr' fun i => forall_congr' fun hi => (h i hi).2

/-- Characteristic polynomial of `Wᵀ W` for the compressed $2 \times 2$ CS block
`W = ![![h * m, c], ![-c, g * m]]` with `c² + m² = 1` and `h * g = 1`. -/
theorem csPencil (m c h g z : ℝ) (unit : c ^ 2 + m ^ 2 = 1) (inv : h * g = 1) :
    ((h * m) ^ 2 + c ^ 2 - z) * (c ^ 2 + (g * m) ^ 2 - z) - (h * m * c - c * g * m) ^ 2 =
      z ^ 2 - (2 + ((h - g) * m) ^ 2) * z + 1 := by
  have a : h * g * m ^ 2 + c ^ 2 = 1 := by rw [inv, one_mul, add_comm, unit]
  have b : (h * g * m ^ 2 + c ^ 2) ^ 2 = 1 := by rw [a, one_pow]
  linear_combination b - 2 * z * a

/-- Reciprocal-root factorization of the characteristic polynomial of `Wᵀ W`. -/
theorem reciprocalRoots (s t d z : ℝ) (inv : s * t = 1) (eq : s - t = d) :
    z ^ 2 - (2 + d ^ 2) * z + 1 = (z - s ^ 2) * (z - t ^ 2) := by
  rw [← eq]
  linear_combination (2 * z - s * t - 1) * inv

/-- Exact `arsinh` singular-value factorization for the compressed $2 \times 2$ CS block:
with `h = exp u`, `g = exp (-u)`, and `x = arsinh (m * sinh u)`, the characteristic
polynomial of `Wᵀ W` equals `(z - exp (2 * x)) * (z - exp (-2 * x))`. -/
theorem csArsinhRoots (m c u z : ℝ) (unit : c ^ 2 + m ^ 2 = 1) :
    let h := exp u
    let g := exp (-u)
    let x := arsinh (m * sinh u)
    ((h * m) ^ 2 + c ^ 2 - z) * (c ^ 2 + (g * m) ^ 2 - z) - (h * m * c - c * g * m) ^ 2 =
      (z - exp (2 * x)) * (z - exp (-2 * x)) := by
  dsimp only
  have hinv : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have xinv : exp (arsinh (m * sinh u)) * exp (-arsinh (m * sinh u)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hdiff : exp (arsinh (m * sinh u)) - exp (-arsinh (m * sinh u)) =
      (exp u - exp (-u)) * m := by
    set x := arsinh (m * sinh u)
    have h1 : exp x - exp (-x) = 2 * sinh x := by rw [sinh_eq x]; ring
    rw [h1, show sinh x = m * sinh u from sinh_arsinh _, sinh_eq u]
    ring
  have hsq1 : exp (arsinh (m * sinh u)) ^ 2 = exp (2 * arsinh (m * sinh u)) := by
    rw [sq, ← exp_add, two_mul]
  have hsq2 : exp (-arsinh (m * sinh u)) ^ 2 = exp (-2 * arsinh (m * sinh u)) := by
    rw [sq, ← exp_add]; congr 1; ring
  rw [csPencil m c (exp u) (exp (-u)) z unit hinv,
      reciprocalRoots (exp (arsinh (m * sinh u))) (exp (-arsinh (m * sinh u)))
        ((exp u - exp (-u)) * m) z xinv hdiff, hsq1, hsq2]

end ManybodyConverse
