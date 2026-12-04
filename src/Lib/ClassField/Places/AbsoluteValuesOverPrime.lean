module

public import Lib.ClassField.Places.AbsoluteValues
public import TauCeti.NumberTheory.NumberField.PlacesOver.ValuationSubring
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
import Lib.ClassField.Places.ValuationSubrings

/-! # Normalised places above a finite prime

For a finite place of the algebraic closure `Ω`, its closed unit ball is a valuation subring.
`New.finitePlacesOverEquiv` restricts this correspondence to the places above a specified finite
prime of a number field. The absolute value on the base field is normalised on `ℚ`. -/

@[expose] public section

namespace New
open NumberField

variable {K : Type*} [Field K] [NumberField K] [Algebra K Ω]

/-- The unit ball lies over `v` precisely when the normalised absolute value restricts
to the normalised place of `v`. -/
theorem isPlaceOver_valuationSubring_iff_under_eq {w : AbsoluteValue.Place Ω}
    (hw : IsNonarchimedean w.val) (v : FinPlace K) :
    IsPlaceOver (w.val.valuationSubring hw) v ↔ w.under K = (FinitePlace.mk v).toPlace := by
  rw [isPlaceOver_iff_isEquiv_adicAbv (w := w.val)
      (fun _ ↦ AbsoluteValue.mem_valuationSubring_iff hw),
    ← AbsoluteValue.Place.isEquiv_iff_eq]
  have adic : (FinitePlace.mk v).val = HeightOneSpectrum.adicAbv K v := by
    ext x
    rw [← FinitePlace.coe_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding]
  rw [AbsoluteValue.Place.val_under, ← adic]
  have norm := (FinitePlace.mk v).isEquiv_toPlace
  exact ⟨fun h ↦ h.trans norm, fun h ↦ h.trans norm.symm⟩

/-- A place restricting to the normalised place of a finite prime is nonarchimedean. -/
theorem isNonarchimedean_of_under_eq_toPlace {w : AbsoluteValue.Place Ω} {v : FinPlace K}
    (h : w.under K = (FinitePlace.mk v).toPlace) : IsNonarchimedean w.val := by
  apply (AbsoluteValue.isNonarchimedean_iff_of_liesOver w.val (w.val.under K)).2
  rw [← AbsoluteValue.Place.val_under, h]
  exact (FinitePlace.mk v).isNonarchimedean_toPlace

/-- A valuation subring over a finite prime is proper: the nonzero residue cardinality
has value less than one. -/
theorem IsPlaceOver.ne_top {A : ClosurePlace} {v : FinPlace K} (h : IsPlaceOver A v) :
    A ≠ ⊤ := by
  intro htop
  have small : A.valuation (v.q : Ω) < 1 := IsPlaceOver.valuation_q_lt_one h
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at small
  exact small.elim (Nat.cast_ne_zero.mpr v.q_pos.ne') fun outside ↦
    outside (htop ▸ ValuationSubring.mem_top _)

/-- Above a specified finite prime, taking the closed unit ball is a bijection
from normalised absolute-value places to the repository's valuation subrings. -/
noncomputable def finitePlacesOverEquiv (v : FinPlace K) :
    {w : AbsoluteValue.Place Ω // w.under K = (FinitePlace.mk v).toPlace} ≃
      {A : ClosurePlace // IsPlaceOver A v} := by
  let ball (w : {w : AbsoluteValue.Place Ω // w.under K = (FinitePlace.mk v).toPlace}) :
      {A : ClosurePlace // IsPlaceOver A v} :=
    ⟨w.val.val.valuationSubring (isNonarchimedean_of_under_eq_toPlace w.property),
      (isPlaceOver_valuationSubring_iff_under_eq _ v).2 w.property⟩
  refine Equiv.ofBijective ball ⟨fun w u h ↦ ?_, fun A ↦ ?_⟩
  · exact Subtype.ext (AbsoluteValue.Place.eq_of_valuationSubring_eq
      (isNonarchimedean_of_under_eq_toPlace w.property)
      (isNonarchimedean_of_under_eq_toPlace u.property) (congrArg Subtype.val h))
  · obtain ⟨w, hw, hball⟩ := AbsoluteValue.Place.exists_valuationSubring_eq
      (IsPlaceOver.ne_top A.property)
    have hbase : w.under K = (FinitePlace.mk v).toPlace := by
      apply (isPlaceOver_valuationSubring_iff_under_eq hw v).1
      rw [hball]
      exact A.property
    exact ⟨⟨w, hbase⟩, Subtype.ext hball⟩

/-- The forward map takes the closed unit ball of the specified absolute value. -/
@[simp] theorem coe_finitePlacesOverEquiv_apply (v : FinPlace K)
    (w : {w : AbsoluteValue.Place Ω // w.under K = (FinitePlace.mk v).toPlace}) :
    (finitePlacesOverEquiv v w).val = w.val.val.valuationSubring
      (isNonarchimedean_of_under_eq_toPlace w.property) := rfl

end New
