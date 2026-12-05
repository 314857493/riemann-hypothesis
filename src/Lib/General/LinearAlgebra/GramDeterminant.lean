module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Aesop.BuiltinRules
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
public import Lib.Speed
import Lib.General.LinearAlgebra.MinorProducts
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue

/-!
# Gram determinants

* `New.exists_extend_basis_of_span_eq_top`: an independent family is completed to a basis by members
  of a spanning set.
* `New.det_gram_comp`: `det ⟨u x_i, u x_k⟩ = (normDet u)² det ⟨x_i, x_k⟩` for a family `x` of as
  many vectors as the dimension of the source of `u`; here `(normDet u)² = det (u* u)`.
* `New.norm_det_mul_det_gram_mul_det_le_one`: a bound on a Gram determinant times `conj (det u')`
  and `det u` in a nonarchimedean field when the inner products of the families transformed by `u'`
  and `u` have norm at most `1`.

Notions from other files:

* `Matrix.gram ℂ x`: the matrix of the inner products `⟨x_i, x_k⟩`.
-/

@[expose] public section

open Module Submodule Real LinearMap Matrix Fintype NormedField InnerProductSpace

open scoped ComplexOrder

namespace New

section Basis

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A linearly independent family `y` in a finite-dimensional space is completed to a basis by
finitely many members `z` of a given spanning set `S`. -/
lemma exists_extend_basis_of_span_eq_top {n : ℕ} {S : Set V} {y : Fin n → V}
    (hy : LinearIndependent F y) (hS : span F S = ⊤) :
    ∃ (n' : ℕ) (z : Fin n' → V),
      (∀ i : Fin n', z i ∈ S) ∧
      LinearIndependent F (Sum.elim y z) ∧
      finrank F V = n + n' := by
  -- Choose a basis `w` of `V ⧸ span y` among the images of members of `S`, and lift it to `z`.
  let Y : Submodule F V := span F (Set.range y)
  obtain ⟨w, hw, -, w_indep⟩ := exists_fun_fin_finrank_span_eq F (Y.mkQ '' S)
  choose z hz hzw using fun i ↦ (Set.mem_image _ _ _).mp (hw i)
  have z_indep : LinearIndependent F (Y.mkQ ∘ z) := by rwa [← funext hzw] at w_indep
  refine ⟨_, z, hz, (linearIndependent_span hy).sumElim_of_quotient z z_indep, ?_⟩
  have image_spans : span F (Y.mkQ '' S) = ⊤ := by simp [span_image, hS, range_mkQ]
  rw [image_spans, finrank_top, ← Y.finrank_quotient_add_finrank, finrank_span_eq_card hy,
    Fintype.card_fin, add_comm]

end Basis

section Gram

variable {W H S : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Module.Finite ℂ W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S] [DecidableEq S]

/-- For a linear map `u` and a family `x` of `dim W` vectors of `W`, the Gram determinant of
`u ∘ x` is that of `x` times `(normDet u) ^ 2`, where `normDet u` is the square root of
`det (u* u)`. -/
lemma det_gram_comp (u : W →ₗ[ℂ] H) (x : S → W) (h_card : finrank ℂ W = card S) :
    (gram ℂ (u ∘ x)).det = u.normDet ^ 2 * (gram ℂ x).det := by
  simpa [Complex.ofReal_pow] using u.det_gram_comp_eq_normDet_sq_mul x h_card

/-- Let `φ` be a family of vectors, `u'` and `u` square matrices, and `ι` a ring homomorphism from
`ℂ` to a nonarchimedean normed field. If the inner products of the transformed families
`∑ c, u' a c • φ c` and `∑ c, u b c • φ c` all have norm at most `1` under `ι`, then so does
`conj (det u') · det ⟨φ_i, φ_k⟩ · det u`, the determinant of these products. -/
lemma norm_det_mul_det_gram_mul_det_le_one {F : Type} [NormedField F] [IsUltrametricDist F]
    (ι : ℂ →+* F) {φ : S → H} {u u' : Matrix S S ℂ}
    (h_inner : ∀ a b : S, ‖ι ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ‖ ≤ 1) :
    ‖ι (starRingEnd ℂ u'.det)‖ * ‖ι (gram ℂ φ).det‖ * ‖ι u.det‖ ≤ 1 := by
  have h_entry (a b : S) :
      (u'ᴴᵀ * (gram ℂ φ * uᵀ)) a b = ⟪∑ c : S, u' a c • φ c, ∑ c : S, u b c • φ c⟫_ℂ := by
    simp only [← star_dotProduct_gram_mulVec, Matrix.mul_apply, dotProduct, mulVec,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Pi.star_apply]
  have h_det : ‖(ι.mapMatrix (u'ᴴᵀ * (gram ℂ φ * uᵀ))).det‖ ≤ 1 :=
    Matrix.abv_det_le_one_of_isNonarchimedean (abv := NormedField.toAbsoluteValue F)
      IsUltrametricDist.isNonarchimedean_norm fun a b ↦ by
        simpa only [NormedField.toAbsoluteValue_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          h_entry] using h_inner a b
  rw [← ι.map_det] at h_det
  simpa [mul_assoc] using h_det

end Gram

end New
