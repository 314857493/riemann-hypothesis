module

public import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.Adelic.Adeles.SemilocalProducts
import TauCeti.Analysis.Matrix.Normed
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.NumberField.CMField.GramData
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GenusGram
import New.Spanning.RemainingTerms.Box

/-!
# Explicit bound for the number of classes in the genus

This file gives a crude explicit bound `New.Space.card_stdClasses_le` for the number of classes
`New.StdClasses (New.stdLevel E n)` in the genus of the standard lattice. A class is determined
by the Gram matrix `G` of a short basis of its lattice and a rational approximation `X` of the
change of basis. Both `G` and `G X` have integral entries of bounded size, and such matrices are
counted.

## Main definitions and results

* `New.Space.card_stdClasses_le`: an explicit bound for the number of classes
  `New.StdClasses (New.stdLevel E n)`, for a CM field `E` with `f` infinite places and a natural
  number `N ≠ 0` in the different of `E`.
* `New.Space.stdClasses_eq_of_gram_eq`: two classes `g`, `g'` in `Γ \ G_f / K₀` are equal if
  there are `Y`, `Y'` in `GL n E` with the same Gram matrix such that `A' A⁻¹` has entries in
  `Ô E`, where `A = g.out⁻¹ Y` and `A' = g'.out⁻¹ Y'`.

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

/-- If `M` is an `m × n` matrix and `M'` is an `n × l` matrix over a semiring `E` whose entries
have norms at most `a` and `b` under a ring homomorphism `φ : E →+* K` into a seminormed ring
with multiplicative norm, then each entry of `M * M'` has norm at most `#n · a b`. -/
lemma norm_map_mul_apply_le {E K m n l : Type*} [Semiring E] [SeminormedRing K]
    [NormMulClass K] [Fintype n] (φ : E →+* K) {M : Matrix m n E} {M' : Matrix n l E} {a b : ℝ}
    (hM : ∀ i k, ‖φ (M i k)‖ ≤ a) (hM' : ∀ k j, ‖φ (M' k j)‖ ≤ b) (i : m) (j : l) :
    ‖φ ((M * M') i j)‖ ≤ card n * (a * b) := by
  simpa only [← Matrix.map_mul, Matrix.map_apply] using
    Matrix.norm_mul_apply_le_of_le (M.map φ) (M'.map φ) i j (hM i) (fun k ↦ hM' k j)

section GramBounds

variable {E n : Type} [Field E] [CMType E] [Fintype n]

/-- Let `c = shortBasisConst E n N = 6 N (f #n)²`, with `f` the number of infinite places of `E`.
If at the infinite place `w` (with embedding `Φ w`) the entries of `Y` have size at most `c` and
those of `X` at most `(2 f)² N`, then the entries of `Yᴴ Y` and `Yᴴ Y X` have size at most `c³`. -/
lemma norm_gram_apply_le_cube {N : ℕ}
    [NeZero N] {Y X : Matrix n n E} {w : InfinitePlace E}
    (hY : ∀ i j : n, ‖Φ w (Y i j)‖ ≤ shortBasisConst E n N)
    (hX : ∀ i j : n, ‖Φ w (X i j)‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N) (i j : n) :
    ‖Φ w ((Yᴴ * Y) i j)‖ ≤ shortBasisConst E n N ^ 3 ∧
      ‖Φ w ((Yᴴ * Y * X) i j)‖ ≤ shortBasisConst E n N ^ 3 := by
  rw [shortBasisConst] at hY ⊢
  simpa only [Core.numInfPlaces, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, max_le_iff] using
    Matrix.max_norm_conjTranspose_mul_self_apply_norm_conjTranspose_mul_self_mul_apply_le
      Y X (Φ w) (N := N) i j (by simpa [Core.numInfPlaces] using hY)
      (by simpa [Core.numInfPlaces] using fun k ↦ hX k j)

/-- Both definitions extend field conjugation continuously to the finite adeles. -/
private lemma finiteAdeleConj_eq (E : Type) [Field E] [CMType E] :
    ⇑(adeleMap (starRingEnd E)) = ⇑(IsCMField.finiteAdeleConj E) := by
  funext a
  refine denseRange_algebraMap_finAdele.eq (fun x : E ↦ ?_) (continuous_adeleMap _) ?_ a
  · exact (adeleMap_algebraMap (starRingEnd E) x).trans
      (IsCMField.finiteAdeleConj_algebraMap x).symm
  · rw [IsCMField.finiteAdeleConj_def]
    exact TauCeti.GlobalNumberFields.continuous_finiteAdeleEquiv E E
      (IsCMField.complexConj E).toRingEquiv

/-- The same conjugation gives the same unitary group of the identity form. -/
private lemma stdFiniteGroup_eq (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    U (1 : Matrix n n (𝔸f E)) = TauCeti.finiteAdelicUnitaryGroup E n := by
  ext g
  rw [mem_unitaryGroupOf_iff, Matrix.mul_one, Matrix.star_eq_conjTranspose, Matrix.conjTranspose]
  change g.val.transpose.map (adeleMap (starRingEnd E)) * g.val = 1 ↔ _
  rw [finiteAdeleConj_eq]
  let : StarRing (𝔸f E) := IsCMField.instStarRingFiniteAdeleRing
  exact mem_unitaryGroup_iff'.symm.trans TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.symm

/-- Let `g` be a finite adelic unitary matrix and `Y`, `Z` matrices over `E` such that `g Y` and
`g Z` have entries in the integral finite adeles `Ô E`. Then the entries of `Yᴴ Z` are algebraic
integers. -/
lemma isIntegral_conjTranspose_mul_apply [DecidableEq n] (g : Gf E n) {Y Z : Matrix n n E}
    (hY : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Y.map (algebraMap E (𝔸f E))))
    (hZ : IsIntMatrix (Ô E) ((g : Matrix n n (𝔸f E)) * Z.map (algebraMap E (𝔸f E)))) (i j : n) :
    IsIntegral ℤ ((Yᴴ * Z) i j) := by
  let : StarRing (𝔸f E) := IsCMField.instStarRingFiniteAdeleRing
  have hg : g.val ∈ TauCeti.finiteAdelicUnitaryGroup E n := (stdFiniteGroup_eq E n).le g.property
  have hgram : (g.val.val)ᴴ * g.val.val = 1 :=
    mem_unitaryGroup_iff'.mp
      ((TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup (g := g.val)).mp hg)
  exact Matrix.isIntegral_conjTranspose_mul_apply_of_adelic (E := E) (Y := Y) (Z := Z) g.val.val
    hgram i j (hY · i) (hZ · j)

/-- Let `g`, `g'` be double cosets in `StdClasses K₀ = Γ \ G_f / K₀`, with representatives `g.out`,
`g'.out`, and let `Y`, `Y'` in `GL n E` have the same Gram matrix. Put `A = g.out⁻¹ Y` and
`A' = g'.out⁻¹ Y'`. If `A' A⁻¹` has entries in `Ô`, then `g' = g`. -/
lemma stdClasses_eq_of_gram_eq [DecidableEq n] {g g' : StdClasses (stdLevel E n)} {Y Y' : GL n E}
    {A A' : GL n (𝔸f E)}
    (hA : A = (g.out⁻¹ : Gf E n) * Y.map (algebraMap E (𝔸f E)))
    (hA' : A' = (g'.out⁻¹ : Gf E n) * Y'.map (algebraMap E (𝔸f E)))
    (h_gram : (Y' : Matrix n n E)ᴴ * Y' = (Y : Matrix n n E)ᴴ * Y)
    (h_int : IsIntMatrix (Ô E) (A' * A⁻¹).val) : g' = g := by
  -- `γ = Y Y'⁻¹` is a rational isometry, since the Gram matrices agree.
  have h_isom : Y * Y'⁻¹ ∈ U (stdSpace E n).J :=
    mem_unitaryGroupOf_iff.2 <| gram_mul_of_gram_eq rfl 
      (gram_inv_of_gram_eq (by simpa using h_gram))
  let γ : Gf E n := (stdSpace E n).embFin ⟨Y * Y'⁻¹, h_isom⟩
  have hγ_mem : γ ∈ (stdSpace E n).Γf := ⟨_, rfl⟩
  -- We have `g.out = γ g'.out k` with `k = A' A⁻¹`.
  let k : Gf E n := (γ * g'.out)⁻¹ * g.out
  have hk_eq : (k : GL n (𝔸f E)) = A' * A⁻¹ := by simp [k, γ, hA, hA', mul_assoc]
  have hk_mem : k ∈ stdLevel E n := by rwa [mem_stdLevel, hk_eq]
  exact Quotient.out_equiv_out.1 (rel_iff.2 ⟨γ, hγ_mem, k, hk_mem, by simp [k, mul_assoc]⟩)

end GramBounds

/-- The genus of the standard Hermitian space has the same double cosets in both descriptions:
the identification preserves its rational points and its integral level. -/
private def stdClassesEquivGenus (E n : Type) [Field E] [CMType E] [Fintype n] [DecidableEq n] :
    StdClasses (stdLevel E n) ≃ DoubleCoset.Quotient
      ((TauCeti.FramedHermitianSpace.standard E n).finiteRationalPoints :
        Set (TauCeti.finiteAdelicUnitaryGroup E n)) (TauCeti.integralAdelicUnitaryGroup E n) := by
  let e : Gf E n ≃* TauCeti.finiteAdelicUnitaryGroup E n :=
    MulEquiv.subgroupCongr (stdFiniteGroup_eq E n)
  apply DoubleCoset.quotientCongr _ _ e
  · ext g
    apply (Subgroup.mem_map_equiv (f := e)).trans
    rw [TauCeti.FramedHermitianSpace.mem_finiteRationalPoints_iff]
    simp only [TauCeti.FramedHermitianSpace.frame_standard, Prod.snd_one, inv_one, one_mul, mul_one,
      Space.Γf, MonoidHom.mem_range]
    let r : U (stdSpace E n).J ≃*
        unitaryGroupOf (TauCeti.FramedHermitianSpace.standard E n).gram :=
      MulEquiv.subgroupCongr (by rw [TauCeti.FramedHermitianSpace.gram_standard]; rfl)
    apply r.toEquiv.exists_congr
    intro x
    change (stdSpace E n).embFin x = e.symm g ↔ (GeneralLinearGroup.map _ x.val) = g.val
    rw [← stdSpace_embFin]
    exact ⟨congrArg (fun t : Gf E n ↦ t.val), fun h ↦ Gf.val_ext E n (k := e.symm g) h⟩
  · ext g
    exact (Subgroup.mem_map_equiv (f := e)).trans
      (mem_stdLevel.trans TauCeti.mem_integralAdelicUnitaryGroup_iff.symm)

/-- Let `E` be a CM field with `f` infinite places, `N ≠ 0` a natural number in the different of
`E`, and `r = #n`. Then the set `StdClasses K₀` of double cosets `Γ \ G_f / K₀` has at most
`(1 + 2 c³) ^ (4 f r²)` elements, where `c = shortBasisConst E n N = 6 N (f r)²`. -/
lemma card_stdClasses_le {E : Type} [Field E] [CMType E] {N : ℕ} [NeZero N]
    (hN_different : (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E)) {n : Type} [Fintype n] [DecidableEq n] :
    Nat.card (StdClasses (stdLevel E n)) ≤
      (1 + 2 * shortBasisConst E n N ^ 3) ^ (4 * Core.numInfPlaces E * card n ^ 2) := by
  -- Approximate each entry of the inverse change of basis by a small rational element.
  have h_near (y : 𝔸f E) : ∃ a : E, y - algebraMap E (𝔸f E) a ∈ Ô E ∧
      ∀ w : InfinitePlace E, ‖Φ w a‖ ≤ (2 * Core.numInfPlaces E) ^ 2 * N := by
    simpa using exists_principal_near_of_mem_differentIdeal NeZero.out hN_different 0 y
  choose approx h_int h_le using h_near
  -- Tau Ceti counts the genus classes from the bounds on the two Gram matrices.
  have h_count := TauCeti.FramedHermitianSpace.finite_and_natCard_doubleCosetQuotient_standard_le
    E n (R := (shortBasisConst E n N : ℝ) ^ 3) (fun g ↦ by
      let g' : Gf E n := ⟨g.val, (stdFiniteGroup_eq E n).ge g.property⟩
      obtain ⟨Y, hY, hY_le⟩ := exists_short_basis_stdSpace hN_different g'
      let A : GL n (𝔸f E) := g.val⁻¹ * Y.map (algebraMap E (𝔸f E))
      let X := A⁻¹.val.map approx
      refine ⟨Y, X, hY, fun i j ↦ h_int _, fun w i j ↦ ?_⟩
      rw [max_le_iff]
      simpa only [PlaceEmbedding.norm_apply] using
        norm_gram_apply_le_cube (Y := (Y : Matrix n n E)) (X := X)
          (hY_le (Φ w)) (fun i j ↦ h_le _ w) i j)
  rw [Nat.card_congr (stdClassesEquivGenus E n)]
  exact_mod_cast h_count.2

end New.Space

end ClassCountBound

end
