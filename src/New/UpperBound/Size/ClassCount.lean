module

public import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.Adelic.Adeles.SemilocalProducts
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.NumberField.CMField.GramData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GenusGram
import New.Spanning.RemainingTerms.Box

/-!
# Explicit bound for the number of classes in the genus

This file gives a crude explicit bound `New.Space.card_stdClasses_le` for the number of classes
`New.StdClasses (New.stdLevel E n)` in the genus of the standard lattice. We identify these
classes with the double cosets of the standard Hermitian genus. A short basis and a rational
approximation give the bounds on Gram matrix entries required by Tau Ceti’s class-number theorem.

## Main definitions and results

* `New.Space.card_stdClasses_le`: an explicit bound for the number of classes
  `New.StdClasses (New.stdLevel E n)`, for a CM field `E` with `f` infinite places and a natural
  number `N ≠ 0` in the different of `E`.

Notions from other files:
* `New.StdClasses K`: the double cosets `Γ \ G_f / K` of the finite adelic unitary group `G_f` of
  the form `∑ x_i \bar x_i` by its rational points `Γ` and a subgroup `K`.
* `New.stdLevel`: the subgroup `K₀ = G_f ∩ GL_n(Ô)`, the stabiliser of the standard lattice `Ô^n`.

## Relation to the literature

See `New.UpperBound.Size.Estimates` for related work.
-/

@[expose] public section

noncomputable section

section ClassCountBound

open NumberField Matrix Fintype DoubleCoset Units

namespace New.Space

attribute [local instance 2000] New.instStarRing𝔸f

/-- Both definitions extend field conjugation continuously to the finite adeles. -/
private lemma finiteAdeleConj_eq (E : Type) [Field E] [CMType E] :
    ⇑(adeleMap (starRingEnd E)) = ⇑(IsCMField.finiteAdeleConj E) := by
  refine adeleMap_eq_of_continuous (starRingEnd E) _ ?_ IsCMField.finiteAdeleConj_algebraMap
  rw [IsCMField.finiteAdeleConj_def]
  fun_prop

/-- The same conjugation gives the same unitary group of the identity form. -/
private lemma stdFiniteGroup_eq (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    U (1 : Matrix n n (𝔸f E)) = TauCeti.finiteAdelicUnitaryGroup E n := by
  ext g
  rw [mem_unitaryGroupOf_iff, Matrix.mul_one, Matrix.star_eq_conjTranspose, Matrix.conjTranspose]
  change g.val.transpose.map (adeleMap (starRingEnd E)) * g.val = 1 ↔ _
  rw [finiteAdeleConj_eq]
  let : StarRing (𝔸f E) := IsCMField.instStarRingFiniteAdeleRing
  exact mem_unitaryGroup_iff'.symm.trans TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.symm

section GramBounds

variable {E n : Type} [Field E] [CMType E] [Fintype n]

/-- Let `c = shortBasisConst E n N = 6 N (f #n)²`, with `f` the number of infinite places of `E`.
If at the infinite place `w` (with embedding `Φ w`) the entries of `Y` have size at most `c` and
those of `X` at most `(2 f)² N`, then the entries of `Yᴴ Y` and `Yᴴ Y X` have size at most `c³`. -/
lemma norm_gram_apply_le_cube {N : ℕ}
    {Y X : Matrix n n E} {w : InfinitePlace E}
    (hY : ∀ i j : n, ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N)
    (hX : ∀ i j : n, ‖Φ w (X i j)‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N) (i j : n) :
    ‖Φ w ((Yᴴ * Y) i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
      ‖Φ w ((Yᴴ * Y * X) i j)‖ ≤ shortBasisConst E n N ^ 3 := by
  have h := max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
    Y X (Φ w) i j (by simpa [shortBasisConst, Core.numInfPlaces] using hY)
    fun k ↦ by simpa [Core.numInfPlaces] using hX k j
  simpa only [max_le_iff, shortBasisConst, Core.numInfPlaces, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat] using h

end GramBounds

/-- The isomorphism between the local finite adelic unitary group `Gf E n` and Tau Ceti's
`TauCeti.finiteAdelicUnitaryGroup E n`. -/
private def stdFiniteGroupEquiv (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    Gf E n ≃* TauCeti.finiteAdelicUnitaryGroup E n :=
  MulEquiv.subgroupCongr (stdFiniteGroup_eq E n)

/-- Under `stdFiniteGroupEquiv E n`, the rational points `(stdSpace E n).Γf` map onto
`(TauCeti.FramedHermitianSpace.standard E n).finiteRationalPoints`. -/
private lemma map_stdSpace_Γf_eq_finiteRationalPoints (E n : Type) [Field E] [CMType E]
    [Fintype n] [DecidableEq n] :
    Subgroup.map (stdFiniteGroupEquiv E n).toMonoidHom (stdSpace E n).Γf =
      (TauCeti.FramedHermitianSpace.standard E n).finiteRationalPoints := by
  ext g
  apply (Subgroup.mem_map_equiv (f := stdFiniteGroupEquiv E n)).trans
  rw [TauCeti.FramedHermitianSpace.mem_finiteRationalPoints_iff]
  simp only [TauCeti.FramedHermitianSpace.frame_standard, Prod.snd_one, inv_one, one_mul, mul_one,
    Space.Γf, MonoidHom.mem_range]
  let r : U (stdSpace E n).J ≃*
      unitaryGroupOf (TauCeti.FramedHermitianSpace.standard E n).gram :=
    MulEquiv.subgroupCongr (by rw [TauCeti.FramedHermitianSpace.gram_standard]; rfl)
  apply r.toEquiv.exists_congr
  intro x
  change (stdSpace E n).embFin x = (stdFiniteGroupEquiv E n).symm g ↔
    (GeneralLinearGroup.map _ x.val) = g.val
  rw [← stdSpace_embFin]
  exact ⟨congrArg (fun t : Gf E n ↦ t.val),
    fun h ↦ Gf.val_ext E n (k := (stdFiniteGroupEquiv E n).symm g) h⟩

/-- The genus of the standard Hermitian space has the same double cosets in both descriptions:
the identification preserves its rational points and its integral level. -/
private def stdClassesEquivGenus (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    StdClasses (stdLevel E n) ≃ DoubleCoset.Quotient
      ((TauCeti.FramedHermitianSpace.standard E n).finiteRationalPoints :
        Set (TauCeti.finiteAdelicUnitaryGroup E n)) (TauCeti.integralAdelicUnitaryGroup E n) := by
  apply DoubleCoset.quotientCongr _ _ (stdFiniteGroupEquiv E n)
  · exact map_stdSpace_Γf_eq_finiteRationalPoints E n
  · ext g
    exact (Subgroup.mem_map_equiv (f := stdFiniteGroupEquiv E n)).trans
      (mem_stdLevel.trans TauCeti.mem_integralAdelicUnitaryGroup_iff.symm)

/-- Given `N ≠ 0` in the different of `E` and `g` in the finite adelic unitary group, there are a
rational basis `Y : GL n E` and an approximation `X` to `(g⁻¹ Y)⁻¹` such that `g⁻¹ Y` and
`(g⁻¹ Y)⁻¹ - X` are integral and the entries of `Yᴴ Y` and `Yᴴ Y X` have norm at most
`(shortBasisConst E n N)³` at every infinite place. -/
private lemma exists_short_basis_and_approx {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n]
    (g : TauCeti.finiteAdelicUnitaryGroup E n) :
    ∃ (Y : GL n E) (X : Matrix n n E),
      let A := g.val⁻¹ * Y.map (algebraMap E (𝔸f E))
      let O : Subring (Matrix n n (𝔸f E)) :=
        (IsDedekindDomain.FiniteAdeleRing.integralAdeles (𝓞 E) E).toSubring.matrix
      let G := (Y : Matrix n n E)ᴴ * Y
      (A : Matrix n n (𝔸f E)) ∈ O ∧
        ((↑A⁻¹ : Matrix n n (𝔸f E)) - X.map (algebraMap E (𝔸f E))) ∈ O ∧
        ∀ (w : InfinitePlace E) (i j : n),
          max (w (G i j)) (w ((G * X) i j)) ≤ (shortBasisConst E n N : ℝ) ^ 3 := by
  -- Approximate each entry of the inverse change of basis by a small rational element.
  have h_near (y : 𝔸f E) : ∃ a : E, y - algebraMap E (𝔸f E) a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N := by
    simpa using exists_principal_near_of_mem_differentIdeal NeZero.out hN_different 0 y
  choose approx h_int h_le using h_near
  let g' : Gf E n := ⟨g.val, (stdFiniteGroup_eq E n).ge g.property⟩
  obtain ⟨Y, hY, hY_le⟩ := exists_short_basis_stdSpace hN_different g'
  let A : GL n (𝔸f E) := g.val⁻¹ * Y.map (algebraMap E (𝔸f E))
  let X := A⁻¹.val.map approx
  refine ⟨Y, X, hY, fun i j ↦ h_int _, fun w i j ↦ ?_⟩
  rw [max_le_iff]
  simpa only [PlaceEmbedding.norm_apply] using
    norm_gram_apply_le_cube (Y := (Y : Matrix n n E)) (X := X)
      (hY_le (Φ w)) (fun i j ↦ h_le _ w) i j

/-- Let `E` be a CM field with `f` infinite places, `N ≠ 0` a natural number in the different of
`E`, and `r = #n`. Then the set `StdClasses K₀` of double cosets `Γ \ G_f / K₀` has at most
`(1 + 2 c³) ^ (4 f r²)` elements, where `c = shortBasisConst E n N = 6 N (f r)²`. -/
lemma card_stdClasses_le {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n] :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by
  -- Tau Ceti counts the genus classes from the bounds on the two Gram matrices.
  have h_count := TauCeti.FramedHermitianSpace.finite_and_natCard_doubleCosetQuotient_standard_le
    E n (R := (shortBasisConst E n N : ℝ) ^ 3) (exists_short_basis_and_approx hN_different)
  rw [Nat.card_congr (stdClassesEquivGenus E n)]
  exact_mod_cast h_count.2

end New.Space

end ClassCountBound

end
