import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Spectrahedral Extreme-Point Rank Bound for Bipartite Partial-Trace Fibers

Formalizes the rank bound behind the ancilla dimension step in
the exact first-order commutator quotient identity:

1. `finrank_hermitianSubspace`: the real vector space of `n × n` complex Hermitian
   matrices has real dimension `n²`.
2. `extremePoint_rank_le`: if `ω = B * Bᴴ` is an extreme point of the bipartite
   partial-trace spectrahedron `{ρ ≥ 0 | Tr_S(ρ) = τ}` on `ℂ^{d_S} ⊗ ℂ^{d_{S^c}}`
   with `B : Matrix (Fin d_S × Fin d_{S^c}) (Fin r) ℂ` of full column rank, then
   `r ≤ d_{S^c}` (complex Hermitian Pataki–Choi extreme-point rank bound).
3. `bipartite_rank5_separator`: on `ℂ³ ⊗ ℂ²`, the explicit traceless-marginal
   Hermitian operator `Z₆ = I₆ - 6 |v⟩⟨v|` (`|v⟩ = (|0,0⟩ + |1,1⟩)/√2`) splits
   into positive semidefinite parts `Z₊, Z₋` with identical `S^c` marginal and
   `rank(Z₊) = 5 > 2 = d_{S^c}`, demonstrating why extreme-point reduction is
   necessary to guarantee purification inside an ancilla of dimension `d_{S^c}`.
-/

namespace ManybodyConverse

open Matrix
open scoped ComplexOrder

/-- Partial trace over the `S` register of an operator on `ℂ^{dS} ⊗ ℂ^{dSc}`. -/
def partialTraceS {dS dSc : ℕ}
    (ρ : Matrix (Fin dS × Fin dSc) (Fin dS × Fin dSc) ℂ) :
    Matrix (Fin dSc) (Fin dSc) ℂ :=
  fun t₁ t₂ => ∑ s : Fin dS, ρ (s, t₁) (s, t₂)

/-- The partial-trace fiber `{ρ ≥ 0 | Tr_S(ρ) = τ}` of bipartite positive semidefinite
operators with fixed marginal `τ` on `S^c`. -/
def PartialTraceFiber {dS dSc : ℕ} (τ : Matrix (Fin dSc) (Fin dSc) ℂ) :
    Set (Matrix (Fin dS × Fin dSc) (Fin dS × Fin dSc) ℂ) :=
  {ρ | ρ.PosSemidef ∧ partialTraceS ρ = τ}

/-- Extreme point of a convex set (midpoint characterization). -/
def IsExtremePoint {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ∀ z ∈ K, x = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) → y = z

/-- The real subspace of `n × n` complex Hermitian matrices. -/
def hermitianSubspace (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {M | M.IsHermitian}
  add_mem' hA hB := hA.add hB
  zero_mem' := isHermitian_zero
  smul_mem' c A hA := by
    change (c • A)ᴴ = c • A
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul, hA.apply i j]

/-- Standard `ℝ`-linear equivalence between `n × n` complex Hermitian matrices and
`Fin n × Fin n → ℝ`: diagonal entries hold real parts, upper off-diagonal entries hold
real parts, and lower off-diagonal entries hold imaginary parts. -/
def hermitianEquivReal (n : ℕ) :
    hermitianSubspace n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun M p :=
    if p.1 < p.2 then (M.1 p.1 p.2).re
    else if p.2 < p.1 then (M.1 p.2 p.1).im
    else (M.1 p.1 p.1).re
  map_add' A B := by
    ext ⟨i, j⟩
    dsimp only
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i <;> simp [h1, h2]
  map_smul' c A := by
    ext ⟨i, j⟩
    dsimp only
    by_cases h1 : i < j
    · simp [h1, Complex.real_smul]
    · by_cases h2 : j < i <;> simp [h1, h2, Complex.real_smul]
  invFun f :=
    ⟨fun i j =>
      if i < j then ⟨f (i, j), f (j, i)⟩
      else if j < i then ⟨f (j, i), -f (i, j)⟩
      else ⟨f (i, i), 0⟩,
    Matrix.IsHermitian.ext fun i j => by
      simp only [Complex.star_def]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have hnot : ¬ j < i := hlt.not_gt
        simp [hlt, hnot, Complex.ext_iff]
      · subst heq
        simp [Complex.ext_iff]
      · have hnot : ¬ i < j := hgt.not_gt
        simp [hgt, hnot, Complex.ext_iff]⟩
  left_inv M := by
    ext i j
    have hM := M.2.apply i j
    simp only [Complex.star_def] at hM
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hnot : ¬ j < i := hlt.not_gt
      simp [hlt, hnot]
    · subst heq
      have him : (M.1 i i).im = 0 := by
        have := congrArg Complex.im hM
        simp at this
        linarith
      simp [Complex.ext_iff, him]
    · have hnot : ¬ i < j := hgt.not_gt
      have hre : (M.1 i j).re = (M.1 j i).re := by
        have := congrArg Complex.re hM
        simpa using this.symm
      have him : (M.1 i j).im = -(M.1 j i).im := by
        have := congrArg Complex.im hM
        simpa using this.symm
      simp [hgt, hnot, Complex.ext_iff, hre, him]
  right_inv f := by
    ext ⟨i, j⟩
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [hlt]
    · subst heq
      simp
    · have hnot : ¬ i < j := hgt.not_gt
      simp [hgt, hnot]

/-- The real vector space of `n × n` complex Hermitian matrices has dimension `n²`. -/
theorem finrank_hermitianSubspace (n : ℕ) :
    Module.finrank ℝ (hermitianSubspace n) = n * n := by
  rw [(hermitianEquivReal n).finrank_eq, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin]

private lemma partialTraceS_isHermitian {dS dSc : ℕ}
    {A : Matrix (Fin dS × Fin dSc) (Fin dS × Fin dSc) ℂ} (hA : A.IsHermitian) :
    (partialTraceS A).IsHermitian := by
  ext t₁ t₂
  simp only [Matrix.conjTranspose_apply, partialTraceS, star_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact hA.apply (s, t₁) (s, t₂)

private lemma partialTraceS_add {dS dSc : ℕ}
    (A B : Matrix (Fin dS × Fin dSc) (Fin dS × Fin dSc) ℂ) :
    partialTraceS (A + B) = partialTraceS A + partialTraceS B := by
  ext t₁ t₂
  simp [partialTraceS, Finset.sum_add_distrib]

private lemma partialTraceS_smul {dS dSc : ℕ} (c : ℝ)
    (A : Matrix (Fin dS × Fin dSc) (Fin dS × Fin dSc) ℂ) :
    partialTraceS (c • A) = c • partialTraceS A := by
  ext t₁ t₂
  simp [partialTraceS, Finset.smul_sum]

/-- For any complex Hermitian matrix `M`, there exists `ε > 0` such that both
`1 + ε • M` and `1 - ε • M` are positive semidefinite. -/
private lemma exists_pos_perturb_posSemidef {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε • M).PosSemidef ∧ (1 - ε • M).PosSemidef := by
  set C : ℝ := (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
    linarith
  refine ⟨C⁻¹, inv_pos.mpr hC, ?_, ?_⟩
  · have hH : (1 + C⁻¹ • M).IsHermitian := by
      refine isHermitian_one.add ?_
      exact (hermitianSubspace r).smul_mem C⁻¹ hM
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => ?_⟩
    rw [Complex.nonneg_iff]
    have him : (star x ⬝ᵥ (1 + C⁻¹ • M) *ᵥ x).im = 0 :=
      Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hH x
    refine ⟨?_, him.symm⟩
    have hsplit : (star x ⬝ᵥ (1 + C⁻¹ • M) *ᵥ x).re =
        (∑ i : Fin r, ‖x i‖ ^ 2) + C⁻¹ * (star x ⬝ᵥ M *ᵥ x).re := by
      have hsmul : (C⁻¹ • M) *ᵥ x = C⁻¹ • (M *ᵥ x) := by
        ext i; simp [mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]
      have h1 : star x ⬝ᵥ (1 + C⁻¹ • M) *ᵥ x =
          (star x ⬝ᵥ x) + ((C⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ M *ᵥ x) := by
        rw [add_mulVec, one_mulVec, hsmul, dotProduct_add, dotProduct_smul, Complex.real_smul]
      rw [h1, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
                 Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsplit]
    have hbound : |(star x ⬝ᵥ M *ᵥ x).re| ≤ C * (∑ i : Fin r, ‖x i‖ ^ 2) := by
      calc |(star x ⬝ᵥ M *ᵥ x).re|
          ≤ ‖star x ⬝ᵥ M *ᵥ x‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : Fin r, ∑ j : Fin r, star (x i) * M i j * x j‖ := by
            congr 1
            simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖star (x i) * M i j * x j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hnorm : ‖star (x i) * M i j * x j‖ = ‖M i j‖ * (‖x i‖ * ‖x j‖) := by
              rw [norm_mul, norm_mul, norm_star]; ring
            rw [hnorm]
            have hcs : ‖x i‖ * ‖x j‖ ≤ ∑ k : Fin r, ‖x k‖ ^ 2 := by
              have h2 : 2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
                nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
              have hi : ‖x i‖ ^ 2 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
                  (fun k _ => sq_nonneg _) (Finset.mem_univ i)
              have hj : ‖x j‖ ^ 2 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
                  (fun k _ => sq_nonneg _) (Finset.mem_univ j)
              linarith
            exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖) * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            have hnn : 0 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
              Finset.sum_nonneg fun k _ => sq_nonneg _
            nlinarith
    have hlow : -((∑ i : Fin r, ‖x i‖ ^ 2)) ≤ C⁻¹ * (star x ⬝ᵥ M *ᵥ x).re := by
      have h1 : -(C * (∑ i : Fin r, ‖x i‖ ^ 2)) ≤ (star x ⬝ᵥ M *ᵥ x).re :=
        (abs_le.mp hbound).1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
      rwa [mul_neg, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h2
    linarith
  · have hH : (1 - C⁻¹ • M).IsHermitian := by
      rw [sub_eq_add_neg]
      refine isHermitian_one.add ?_
      have hneg : ((-C⁻¹) • M).IsHermitian := (hermitianSubspace r).smul_mem (-C⁻¹) hM
      rwa [neg_smul] at hneg
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun x => ?_⟩
    rw [Complex.nonneg_iff]
    have him : (star x ⬝ᵥ (1 - C⁻¹ • M) *ᵥ x).im = 0 :=
      Matrix.isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex.mp hH x
    refine ⟨?_, him.symm⟩
    have hsplit : (star x ⬝ᵥ (1 - C⁻¹ • M) *ᵥ x).re =
        (∑ i : Fin r, ‖x i‖ ^ 2) - C⁻¹ * (star x ⬝ᵥ M *ᵥ x).re := by
      have hsmul : (C⁻¹ • M) *ᵥ x = C⁻¹ • (M *ᵥ x) := by
        ext i; simp [mulVec, dotProduct, Complex.real_smul, Finset.mul_sum, mul_assoc]
      have h1 : star x ⬝ᵥ (1 - C⁻¹ • M) *ᵥ x =
          (star x ⬝ᵥ x) - ((C⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ M *ᵥ x) := by
        rw [sub_mulVec, one_mulVec, hsmul, dotProduct_sub, dotProduct_smul, Complex.real_smul]
      rw [h1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
                 Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsplit]
    have hbound : |(star x ⬝ᵥ M *ᵥ x).re| ≤ C * (∑ i : Fin r, ‖x i‖ ^ 2) := by
      calc |(star x ⬝ᵥ M *ᵥ x).re|
          ≤ ‖star x ⬝ᵥ M *ᵥ x‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : Fin r, ∑ j : Fin r, star (x i) * M i j * x j‖ := by
            congr 1
            simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖star (x i) * M i j * x j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : Fin r, ∑ j : Fin r, ‖M i j‖ * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hnorm : ‖star (x i) * M i j * x j‖ = ‖M i j‖ * (‖x i‖ * ‖x j‖) := by
              rw [norm_mul, norm_mul, norm_star]; ring
            rw [hnorm]
            have hcs : ‖x i‖ * ‖x j‖ ≤ ∑ k : Fin r, ‖x k‖ ^ 2 := by
              have h2 : 2 * (‖x i‖ * ‖x j‖) ≤ ‖x i‖ ^ 2 + ‖x j‖ ^ 2 := by
                nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)]
              have hi : ‖x i‖ ^ 2 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
                  (fun k _ => sq_nonneg _) (Finset.mem_univ i)
              have hj : ‖x j‖ ^ 2 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
                Finset.single_le_sum (f := fun k => ‖x k‖ ^ 2)
                  (fun k _ => sq_nonneg _) (Finset.mem_univ j)
              linarith
            exact mul_le_mul_of_nonneg_left hcs (norm_nonneg _)
        _ = (∑ i : Fin r, ∑ j : Fin r, ‖M i j‖) * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            simp_rw [← Finset.sum_mul]
        _ ≤ C * (∑ k : Fin r, ‖x k‖ ^ 2) := by
            have hnn : 0 ≤ ∑ k : Fin r, ‖x k‖ ^ 2 :=
              Finset.sum_nonneg fun k _ => sq_nonneg _
            nlinarith
    have hup : C⁻¹ * (star x ⬝ᵥ M *ᵥ x).re ≤ ∑ i : Fin r, ‖x i‖ ^ 2 := by
      have h1 : (star x ⬝ᵥ M *ᵥ x).re ≤ C * (∑ i : Fin r, ‖x i‖ ^ 2) :=
        (abs_le.mp hbound).2
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hC.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at h2
    linarith

/-- If `B` has injective columns (`B *ᵥ v = 0 → v = 0`), then `B * M * Bᴴ = 0` forces `M = 0`. -/
private lemma mul_conjTranspose_eq_zero_of_injective {α : Type*} [Fintype α] {r : ℕ}
    {B : Matrix α (Fin r) ℂ} (hB : Function.Injective B.mulVec)
    {M : Matrix (Fin r) (Fin r) ℂ} (h0 : B * M * Bᴴ = 0) : M = 0 := by
  have hB0 : ∀ v : Fin r → ℂ, B *ᵥ v = 0 → v = 0 := fun v hv =>
    hB (by simpa [mulVec_zero] using hv)
  rw [Matrix.mul_assoc] at h0
  have hMB : M * Bᴴ = 0 := by
    ext i j
    have hcol : B *ᵥ (fun k => (M * Bᴴ) k j) = 0 := by
      ext a
      have ha := congrFun (congrFun h0 a) j
      simpa [Matrix.mul_apply, mulVec, dotProduct] using ha
    exact congrFun (hB0 _ hcol) i
  have hBMh : B * Mᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hMB
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using this
  have hMh : Mᴴ = 0 := by
    ext i j
    have hcol : B *ᵥ (fun k => Mᴴ k j) = 0 := by
      ext a
      have ha := congrFun (congrFun hBMh a) j
      simpa [Matrix.mul_apply, mulVec, dotProduct] using ha
    exact congrFun (hB0 _ hcol) i
  have := congrArg Matrix.conjTranspose hMh
  simpa [Matrix.conjTranspose_conjTranspose] using this

/-- **Complex Hermitian Pataki–Choi Extreme-Point Rank Bound.**
If `ω = B * Bᴴ` is an extreme point of the bipartite partial-trace fiber
`{ρ ≥ 0 | Tr_S(ρ) = τ}` on `ℂ^{d_S} ⊗ ℂ^{d_{S^c}}` and `B` has `r` linearly
independent columns, then `r ≤ d_{S^c}`. -/
theorem extremePoint_rank_le {dS dSc r : ℕ}
    (τ : Matrix (Fin dSc) (Fin dSc) ℂ)
    (B : Matrix (Fin dS × Fin dSc) (Fin r) ℂ)
    (hB : Function.Injective B.mulVec)
    (hext : IsExtremePoint (PartialTraceFiber τ) (B * Bᴴ)) :
    r ≤ dSc := by
  let Φ : hermitianSubspace r →ₗ[ℝ] hermitianSubspace dSc :=
    { toFun := fun M => ⟨partialTraceS (B * M.1 * Bᴴ),
        partialTraceS_isHermitian (by
          change (B * M.1 * Bᴴ)ᴴ = B * M.1 * Bᴴ
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc, M.2.eq])⟩
      map_add' := fun A C => by
        ext t₁ t₂
        simp [Matrix.mul_add, Matrix.add_mul, partialTraceS_add]
      map_smul' := fun c A => by
        ext t₁ t₂
        simp [Matrix.mul_smul, Matrix.smul_mul, partialTraceS_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro M hM0
    have hpt0 : partialTraceS (B * M.1 * Bᴴ) = 0 := congrArg Subtype.val hM0
    obtain ⟨ε, hεpos, hpos, hneg⟩ := exists_pos_perturb_posSemidef M.2
    let Δ := B * M.1 * Bᴴ
    let ρ₁ := B * (1 + ε • M.1) * Bᴴ
    let ρ₂ := B * (1 - ε • M.1) * Bᴴ
    have hρ₁_eq : ρ₁ = B * Bᴴ + ε • Δ := by
      simp [ρ₁, Δ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hρ₂_eq : ρ₂ = B * Bᴴ - ε • Δ := by
      simp [ρ₂, Δ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hρ₁_mem : ρ₁ ∈ PartialTraceFiber τ := by
      refine ⟨hpos.mul_mul_conjTranspose_same B, ?_⟩
      rw [hρ₁_eq, partialTraceS_add, partialTraceS_smul, hpt0, smul_zero, add_zero]
      exact hext.1.2
    have hρ₂_mem : ρ₂ ∈ PartialTraceFiber τ := by
      refine ⟨hneg.mul_mul_conjTranspose_same B, ?_⟩
      rw [hρ₂_eq, sub_eq_add_neg, ← neg_smul, partialTraceS_add, partialTraceS_smul,
          hpt0, smul_zero, add_zero]
      exact hext.1.2
    have hmid : B * Bᴴ = (1 / 2 : ℝ) • ρ₁ + (1 / 2 : ℝ) • ρ₂ := by
      rw [hρ₁_eq, hρ₂_eq]
      ext p q
      simp [Complex.real_smul]
      ring
    have heq := hext.2 ρ₁ hρ₁_mem ρ₂ hρ₂_mem hmid
    have hΔ0 : Δ = 0 := by
      have hdiff : ρ₁ - ρ₂ = (2 * ε) • Δ := by
        rw [hρ₁_eq, hρ₂_eq]
        ext p q
        simp [Complex.real_smul]
        ring
      rw [heq, sub_self] at hdiff
      have h2ε : (2 * ε : ℝ) ≠ 0 := by positivity
      exact (smul_eq_zero.mp hdiff.symm).resolve_left h2ε
    have hMval : M.1 = 0 := mul_conjTranspose_eq_zero_of_injective hB hΔ0
    exact Subtype.ext hMval
  have hle : Module.finrank ℝ (hermitianSubspace r) ≤
      Module.finrank ℝ (hermitianSubspace dSc) :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [finrank_hermitianSubspace, finrank_hermitianSubspace] at hle
  nlinarith

/-- Explicit $3 \times 2$ separator demonstrating why extreme-point reduction is required
for purification inside $\dim E = d_{S^c} = 2$:
`Z₆ = I₆ - 6 |v⟩⟨v|` on `ℂ³ ⊗ ℂ²` (with `|v⟩ = (|0,0⟩ + |1,1⟩)/√2`) splits as `Z₊ - Z₋`
where `Z₊ = I₆ - |v⟩⟨v|` and `Z₋ = 5 |v⟩⟨v|` are positive semidefinite with identical
marginal `Tr_S(Z₊) = Tr_S(Z₋) = (5/2) I₂`, yet `Z₊` has 5 linearly independent vectors
in its range (`rank(Z₊) ≥ 5 > 2 = d_{S^c}`). -/
noncomputable def bipartiteBellProj : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  fun p q =>
    if (p = (0, 0) ∨ p = (1, 1)) ∧ (q = (0, 0) ∨ q = (1, 1)) then (1 / 2 : ℂ) else 0

noncomputable def rankFivePosPart : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  1 - bipartiteBellProj

noncomputable def rankFiveNegPart : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ :=
  (5 : ℂ) • bipartiteBellProj

theorem bipartite_rank5_separator :
    partialTraceS (rankFivePosPart - rankFiveNegPart) = 0 ∧
    rankFivePosPart.PosSemidef ∧
    rankFiveNegPart.PosSemidef ∧
    rankFivePosPart * rankFiveNegPart = 0 ∧
    ∃ (vecs : Fin 5 → (Fin 3 × Fin 2 → ℂ)),
      LinearIndependent ℂ vecs ∧
      ∀ k : Fin 5, rankFivePosPart *ᵥ vecs k = vecs k := by
  have hP_herm : bipartiteBellProj.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, bipartiteBellProj, Complex.star_def]
    by_cases hp : p = (0, 0) ∨ p = (1, 1) <;> by_cases hq : q = (0, 0) ∨ q = (1, 1) <;>
      simp [hp, hq, map_ofNat]
  have hP_idem : bipartiteBellProj * bipartiteBellProj = bipartiteBellProj := by
    ext p q
    simp only [Matrix.mul_apply, bipartiteBellProj, Fintype.sum_prod_type, Fin.sum_univ_three,
               Fin.sum_univ_two]
    fin_cases p <;> fin_cases q <;> norm_num
  have hZpos_idem : rankFivePosPart * rankFivePosPart = rankFivePosPart := by
    simp only [rankFivePosPart, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
               hP_idem]
    abel
  have hZpos_herm : rankFivePosPart.IsHermitian := isHermitian_one.sub hP_herm
  have hZpos_psd : rankFivePosPart.PosSemidef := by
    have h1 : rankFivePosPart = rankFivePosPartᴴ * rankFivePosPart := by
      rw [hZpos_herm.eq, hZpos_idem]
    rw [h1]
    exact posSemidef_conjTranspose_mul_self rankFivePosPart
  have hP_psd : bipartiteBellProj.PosSemidef := by
    have h1 : bipartiteBellProj = bipartiteBellProjᴴ * bipartiteBellProj := by
      rw [hP_herm.eq, hP_idem]
    rw [h1]
    exact posSemidef_conjTranspose_mul_self bipartiteBellProj
  have hZneg_psd : rankFiveNegPart.PosSemidef := by
    change ((5 : ℝ) • bipartiteBellProj).PosSemidef
    exact hP_psd.smul (by norm_num : (0 : ℝ) ≤ 5)
  have hpt : partialTraceS (rankFivePosPart - rankFiveNegPart) = 0 := by
    ext t₁ t₂
    simp only [partialTraceS, Matrix.sub_apply, rankFivePosPart, rankFiveNegPart,
               bipartiteBellProj, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
               Matrix.zero_apply, Fin.sum_univ_three]
    fin_cases t₁ <;> fin_cases t₂ <;> norm_num
  have horth : rankFivePosPart * rankFiveNegPart = 0 := by
    simp only [rankFivePosPart, rankFiveNegPart, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
               hP_idem, sub_self, smul_zero]
  refine ⟨hpt, hZpos_psd, hZneg_psd, horth, ?_⟩
  let vecs : Fin 5 → (Fin 3 × Fin 2 → ℂ) := fun k p =>
    match k with
    | 0 => if p = (0, 0) then 1 else if p = (1, 1) then -1 else 0
    | 1 => if p = (0, 1) then 1 else 0
    | 2 => if p = (1, 0) then 1 else 0
    | 3 => if p = (2, 0) then 1 else 0
    | 4 => if p = (2, 1) then 1 else 0
  refine ⟨vecs, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun hg (0, 1)
    have h10 := congrFun hg (1, 0)
    have h20 := congrFun hg (2, 0)
    have h21 := congrFun hg (2, 1)
    have h00 := congrFun hg (0, 0)
    simp [Fin.sum_univ_five, vecs] at h01 h10 h20 h21 h00
    intro i
    fin_cases i <;> assumption
  · intro k
    ext p
    simp only [mulVec, dotProduct, rankFivePosPart, bipartiteBellProj, Matrix.sub_apply,
               Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, vecs]
    fin_cases k <;> fin_cases p <;> norm_num

end ManybodyConverse
