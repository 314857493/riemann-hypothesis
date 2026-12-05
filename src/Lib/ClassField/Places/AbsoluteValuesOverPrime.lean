module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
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
  have over {u : FinPlace K} (h : w.under K = (FinitePlace.mk u).toPlace) :
      IsPlaceOver (w.val.valuationSubring hw) u := by
    intro x
    rw [← ValuationSubring.mem_nonunits_iff, AbsoluteValue.mem_nonunits_valuationSubring_iff,
      ← AbsoluteValue.under_apply K, ← AbsoluteValue.Place.val_under, h]
    exact (FinitePlace.mk u).isEquiv_toPlace.lt_one_iff.symm.trans
      (FinitePlace.mk_apply_coe_lt_one_iff u x)
  refine ⟨fun h ↦ ?_, over⟩
  have restricted : IsNonarchimedean (w.under K).val :=
    (AbsoluteValue.isNonarchimedean_iff_of_liesOver w.val (w.under K).val).mp hw
  obtain ⟨u, hu⟩ := FinitePlace.exists_toPlace_eq restricted
  have other := over (u := u.maximalIdeal)
    (by simpa only [FinitePlace.mk_maximalIdeal] using hu.symm)
  have eq : v = u.maximalIdeal := by
    ext x
    exact (h x).symm.trans (other x)
  simpa only [eq, FinitePlace.mk_maximalIdeal] using hu.symm

end New
