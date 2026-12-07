module

public import Lib.ClassField.Places.ValuationSubrings
public import TauCeti.NumberTheory.NumberField.PlacesOver.Place
public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-! # Restriction of finite places

Taking the closed unit ball of a nonarchimedean place converts restriction of its normalised
absolute value into the condition that its valuation subring lies above a given prime. -/

@[expose] public section

namespace New
open NumberField
variable {K L : Type*} [Field K] [Field L] [NumberField K] [CharZero L] [Algebra K L]

/-- A closed unit ball lies over the prime precisely when the normalised place restricts to
the place of that prime. -/
theorem isPlaceOver_valuationSubring_iff_under_eq {w : AbsoluteValue.Place L}
    (hw : IsNonarchimedean w.val) (v : FinPlace K) :
    IsPlaceOver (w.val.valuationSubring hw) v ↔ w.under K = (FinitePlace.mk v).toPlace := by
  let u := FinitePlace.mk v
  -- Normalising the finite absolute value preserves its closed unit ball.
  have prime_ring : u.toPlace.val.valuationSubring u.isNonarchimedean_toPlace =
      (v.valuation K).valuationSubring := by
    ext x
    rw [AbsoluteValue.mem_valuationSubring_iff, Valuation.mem_valuationSubring_iff]
    exact u.isEquiv_toPlace.le_one_iff.symm.trans (FinitePlace.mk_apply_le_one_iff v x)
  -- Restriction pulls back the unit ball, and equivalent normalised places are equal.
  rw [isPlaceOver_iff_comap_eq, ← prime_ring, ← AbsoluteValue.valuationSubring_under hw]
  refine (AbsoluteValue.isEquiv_iff_valuationSubring _ _).symm.trans ?_
  rw [← AbsoluteValue.Place.isEquiv_iff_eq, AbsoluteValue.Place.val_under]

end New
