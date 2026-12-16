module

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChange
public import Lib.General.Algebra.CohomologyBaseChange

/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring, p a prime number, and `S` flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

@[expose] public section

noncomputable section

section Completion

namespace New.Variety

open CoeffAction CategoryTheory Function Ideal TensorProduct Functor ModuleCat ULift H Finset Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

variable (π X) in
/-- `X` is derived π-complete: the map `(x j) ↦ (x j - π • x (j + 1))` on sequences in `X` is
bijective. -/
@[stacks 091S "for a module and a principal ideal, in the form of 091P (7)"]
abbrev IsDerivedComplete : Prop := Bijective (shiftDiff X π)

/-- A π-adically complete module is derived π-complete. -/
@[stacks 091R "(1), for a principal ideal"]
lemma IsDerivedComplete.of_isAdicComplete (h_complete : IsAdicComplete (span {π}) X) :
    IsDerivedComplete π X :=
  ⟨out, out⟩

/-- Successive approximation. Let `f : E → X` be a linear map of derived π-complete modules and
`g : F → X` a family whose image lies in `f E + π • g F`. Then the image of `g` lies in `f E`. -/
lemma IsDerivedComplete.exists_apply_eq_of_approx (hX : IsDerivedComplete π X)
    (hE : IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X)
    (h_approx : ∀ x : F, ∃ (e : E) (y : F), g x = f e + π • g y) (x : F) :
    ∃ e : E, f e = g x :=
  mem_range_of_approx (s := ⟨hE.surjective⟩) (i := ⟨hX.injective⟩) f (fun e ↦ map_smul f π e) g
    h_approx x

/-- Products of derived complete modules over an index type are derived complete. -/
lemma IsDerivedComplete.pi {ι : Type*} (h : IsDerivedComplete π X) :
    IsDerivedComplete π (ι → X) :=
  -- `shiftDiff` acts on sequences in `ι → X` coordinate by coordinate
  (swap_bijective.comp h.comp_left).comp swap_bijective

/-- Derived `π`-completeness in the sense of `New.shiftDiff` implies Tau Ceti's
`TauCeti.IsDerivedComplete` for the principal ideal `(π)`. -/
private lemma IsDerivedComplete.toTauCeti (h : IsDerivedComplete π X) :
    TauCeti.IsDerivedComplete (span {π}) X := by
  rw [TauCeti.isDerivedComplete_iff]
  intro f hf
  obtain ⟨r, rfl⟩ := mem_span_singleton'.1 hf
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ funext fun k ↦ ?_, fun y ↦ ?_⟩
  · -- For each `k`, the sequence `j ↦ r ^ j • x (k + j)` is killed by `shiftDiff X π`.
    have hz : shiftDiff X π (fun j ↦ r ^ j • x (k + j)) = shiftDiff X π 0 := by
      funext j
      have hjk := congrFun hx (k + j)
      simp only [TauCeti.telescope_apply, Pi.zero_apply] at hjk
      simp only [shiftDiff, Pi.zero_apply, smul_zero, sub_zero, pow_succ, mul_smul, ← add_assoc]
      rw [smul_comm π (r ^ j), smul_comm π r, ← mul_smul r π, ← smul_sub, hjk, smul_zero]
    simpa using congrFun (h.injective hz) 0
  · -- Solve `shiftDiff X π (z k) j = r ^ j • y (k + j)` for each `k`;
    -- then `z k 1 = r • z (k + 1) 0`.
    choose z hz using fun k ↦ h.surjective fun j ↦ r ^ j • y (k + j)
    have hshift (k : ℕ) : (fun j ↦ z k (j + 1)) = fun j ↦ r • z (k + 1) j := by
      refine h.injective (funext fun j ↦ ?_)
      have h1 := congrFun (hz k) (j + 1)
      have h2 := congrFun (hz (k + 1)) j
      simp only [shiftDiff] at h1 h2 ⊢
      rw [h1, smul_comm π r, ← smul_sub, h2, ← mul_smul, ← pow_succ',
        show k + 1 + j = k + (j + 1) by omega]
    refine ⟨fun k ↦ z k 0, funext fun k ↦ ?_⟩
    have h0 := congrFun (hz k) 0
    have h1 := congrFun (hshift k) 0
    simp only [TauCeti.telescope_apply, shiftDiff, pow_zero, one_smul, add_zero] at h0 ⊢
    rw [mul_comm, mul_smul, ← h1, h0]

/-- Tau Ceti's `TauCeti.IsDerivedComplete` for `(π)` implies derived `π`-completeness in the sense
of `New.shiftDiff`. -/
private lemma IsDerivedComplete.ofTauCeti (h : TauCeti.IsDerivedComplete (span {π}) X) :
    IsDerivedComplete π X := by
  have h_eq : ⇑(TauCeti.telescope X π) = shiftDiff X π :=
    funext fun x ↦ funext fun j ↦ TauCeti.telescope_apply π x j
  rw [IsDerivedComplete, ← h_eq]
  exact h.bijective (mem_span_singleton_self π)

/-- A retract, up to a power of `π`, of a derived π-complete module is derived π-complete. -/
lemma IsDerivedComplete.of_retract (hE : IsDerivedComplete π E) (m : ℕ) (a : E →ₗ[W] X)
    (b : X →ₗ[W] E) (hab : ∀ x : X, a (b x) = π ^ m • x) :
    IsDerivedComplete π X :=
  IsDerivedComplete.ofTauCeti <| hE.toTauCeti.of_comp_eq_smul a b hab <|
    span_le.2 <| Set.singleton_subset_iff.2 ⟨m, mem_span_singleton_self _⟩

/-- Linear isomorphisms preserve derived completeness across modules. -/
lemma IsDerivedComplete.congr (e : E ≃ₗ[W] X) (hE : IsDerivedComplete π E) :
    IsDerivedComplete π X :=
  hE.of_retract 0 e e.symm (by simp)

/-- Let `W` be a discrete valuation ring, `π : W`, and `S` a `W`-algebra. Assume that
`W`, `S` and the `W`-module `X` are derived π-complete and that `X` has finite rank. Then
`S ⊗[W] X` is derived π-complete. On `S`-modules `π` acts through its image in `S`. -/
lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W]
    (hX : IsDerivedComplete π X) (hW : IsDerivedComplete π W)
    (hS : IsDerivedComplete (algebraMap W S π) S)
    (h_rank : Module.rank W X < Cardinal.aleph0) :
    IsDerivedComplete (algebraMap W S π) (S ⊗[W] X) :=
  IsDerivedComplete.ofTauCeti <| hW.toTauCeti.baseChange hX.toTauCeti h_rank S hS.toTauCeti

/-- If every value of `Φ` is derived `a`-complete, so is the cohomology `Hⁿ(N, Φ)`. -/
lemma IsDerivedComplete.cohomology (h_complete : ∀ A : C, IsDerivedComplete a (Φ.obj A))
    (N : AbFunctor C) (n : ℕ) : IsDerivedComplete a (H N (moduleCoeff Φ) n) := by
  -- `shiftDiff` is induced by an endomorphism `δ` of the coefficients `∏ Φ` (product over `ℕ`).
  -- It is an isomorphism by `h_complete`, and cohomology commutes with products (`H.pi_bijective`).
  let P : AbFunctor C := piAbFunctor fun _ : ℕ ↦ moduleCoeff Φ
  let π (j : ℕ) : P ⟶ moduleCoeff Φ := piAbFunctor.π (fun _ ↦ moduleCoeff Φ) j
  let δ : P ⟶ P := piAbFunctor.lift fun j ↦ π j - π (j + 1) ≫ End.asHom (act a)
  have δ_iso : IsIso δ :=
    (isoOfAppBijective δ fun A ↦ ((h_complete A).congr moduleEquiv.symm :)).isIso_hom
  have square (x : H N P n) :
      (shiftDiff _ a fun j ↦ push N (π j) n x) = fun j ↦ push N (π j) n (push N δ n x) := by
    funext j
    -- `δ ≫ π j = π j - π (j + 1) ≫ act a`, and `push` is additive in the map of coefficients
    have h_sub : pushHom N P (moduleCoeff Φ) n (π j - π (j + 1) ≫ End.asHom (act a)) x =
        pushHom N P (moduleCoeff Φ) n (π j) x -
          pushHom N P (moduleCoeff Φ) n (π (j + 1) ≫ End.asHom (act a)) x := by
      rw [_root_.map_sub, AddMonoidHom.sub_apply]
    simp only [shiftDiff, smul_eq_push, ← push_comp, π, δ]
    exact h_sub.symm
  have push_δ : Bijective (push N δ n) := push_bijective_of_isIso δ_iso n
  have push_π : Bijective fun (x : H N P n) (j : ℕ) ↦ push N (π j) n x := pi_bijective n
  exact (Comparison.bijective_iff_of_comm_sq square push_π push_π).1 push_δ

/-! ### Reduction modulo a scalar and the adic step -/

/-- The sequence `0 → Φ → Φ → G → 0` formed by multiplication by `a` and by `q` is short exact. -/
abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) : Prop :=
  ∃ zero_comp : End.asHom (act a) ≫ q = 0,
    (ShortComplex.mk (End.asHom (act a)) q zero_comp).ShortExact

/-- If every `Φ A` is `m`-torsion-free and `q` is a reduction modulo `m` at every `A`, then
`0 → Φ → Φ → F → 0` is short exact (after the universe lift of `Ab`), the first map being
multiplication by `m`. -/
lemma modShortExact_of_isSMulRegular_of_isReductionMod {F : C ⥤ Ab}
    {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ} (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) m)
    (h_reduction : ∀ A : C, IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) := by
  -- Read multiplication by the natural number `m` as the action of the scalar `(m : S)`.
  obtain ⟨h_inj, h_surj, h_exact⟩ : (∀ A : C, Injective fun x : Φ.obj A ↦ (m : S) • x) ∧
      (∀ A : C, Surjective (q.app A : Φ.obj A → F.obj A)) ∧
      ∀ A : C, Exact (fun x : Φ.obj A ↦ (m : S) • x) (q.app A : Φ.obj A → F.obj A) := by
    simpa [IsSMulRegular, IsReductionMod, forall_and, ← Nat.cast_smul_eq_nsmul S] using
      And.intro h_regular h_reduction
  -- Short exact objectwise, hence as functors to `Ab`; the universe lift is an exact functor.
  obtain ⟨w, h_short⟩ :=
    shortExact_of_app (α := whiskerRight ((m : S) • 𝟙 Φ) (forget₂ (ModuleCat S) Ab)) (g := q)
      h_inj h_exact h_surj
  exact ⟨_,
    h_short.map_of_exact ((whiskeringRight C Ab AddCommGrpCat).obj AddCommGrpCat.uliftFunctor)⟩

/-- `modShortExact_of_isSMulRegular_of_isReductionMod` with both conditions in one hypothesis. -/
lemma modShortExact_of_isReductionMod {F : C ⥤ Ab} {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ}
    (h : ∀ A : C,
      IsSMulRegular (Φ.obj A) m ∧ IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) :=
  modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (h A).left) fun A ↦ (h A).right

/-- A class killed by reduction modulo a is a multiple of a. -/
lemma ModShortExact.exists_smul_eq_of_push_eq_zero (h_exact : ModShortExact a q) {n : ℕ}
    (x : H N (moduleCoeff Φ) n) (hx : push N q n x = 0) :
    ∃ y : H N (moduleCoeff Φ) n, a • y = x := by
  obtain ⟨zero_comp, h_short⟩ := h_exact
  exact x.covariant_sequence_exact₂ N h_short hx

/-- `M` is `c`-divisible: multiplication by `c` on `M` is surjective. -/
def IsSMulDivisible {R : Type*} (M : Type*) [SMul R M] (c : R) : Prop :=
  Surjective (c • · : M → M)

/-- A submodule `K` of a derived π-complete module on which multiplication by `π` is onto is
zero. -/
@[stacks 09B9 "for a principal ideal, and for any divisible submodule"]
lemma IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible (hX : IsDerivedComplete π X)
    {K : Submodule W X} (hK : IsSMulDivisible K π) {x : X} (hx : x ∈ K) : x = 0 := by
  have h_bot := hX.toTauCeti.eq_bot_of_le_pointwise_smul (mem_span_singleton_self π) (K := K)
    (fun y hy ↦ by
      obtain ⟨z, hz⟩ := hK ⟨y, hy⟩
      exact (Submodule.mem_smul_pointwise_iff_exists y π K).2
        ⟨z, z.property, congrArg Subtype.val hz⟩)
  simpa [h_bot] using hx

/-- Given a morphism `(f₁, f₂, g)` of long exact sequences where `g` is bijective in every degree,
every element in the kernel of `f₂ n` is the image under `L.f n` of an element in the kernel of
`f₁ n`. -/
private lemma LongExactSeq.Hom.exists_mem_ker_of_bijective.{u} {L L' : LongExactSeq.{u}}
    {f₁ : ∀ n, L.A n →+ L'.A n} {f₂ : ∀ n, L.B n →+ L'.B n} {g : ∀ n, L.C n →+ L'.C n}
    (h : L.Hom L' f₁ f₂ g) (hg : ∀ n, Bijective (g n)) (n : ℕ) {b : L.B n} (hb : f₂ n b = 0) :
    ∃ z : L.A n, f₁ n z = 0 ∧ L.f n z = b := by
  -- In the rotated sequences `g` becomes `L.f n`, so lifting `b` over `0` needs surjectivity in
  -- degree `n - 1` (and the identity in degree `-1`).
  refine h.rotate.exists_preimage (n := n) ?_ (hg n).injective 0 b (hb.trans (map_zero _).symm)
  cases n with
  | zero =>
    -- degree `-1`: the rotated comparison map is the identity
    exact fun y ↦ ⟨y, rfl⟩
  | succ m =>
    -- degree `n - 1`: `g m` is surjective
    exact (hg m).surjective

/-- Given short exact sequences `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0` whose first maps
are multiplication by `a`, a morphism `β : φ ⋙ Φ ⟶ Φ'` inducing `γ : φ ⋙ G ⟶ G'` on the quotients
yields a morphism between the covariant long exact cohomology sequences along `α`. -/
private lemma Comparison.pull_hom_covariant_mod {q' : moduleCoeff Φ' ⟶ G'} {γ : φ ⋙ G ⟶ G'}
    {zero_comp : End.asHom (act a) ≫ q = 0}
    {zero_comp' : End.asHom (act a) ≫ q' = 0}
    (h_short : (ShortComplex.mk (End.asHom (act a)) q zero_comp).ShortExact)
    (h_short' : (ShortComplex.mk (End.asHom (act a)) q' zero_comp').ShortExact)
    (h_comm : coeffMap β ≫ q' = φ.whiskerLeft q ≫ γ) :
    (LongExactSeq.covariant h_short N).Hom (LongExactSeq.covariant h_short' N')
      ((ofModuleHom φ β).pull α) ((ofModuleHom φ β).pull α) ((of φ γ).pull α) := by
  have h_linear :
      φ.whiskerLeft (act (F := moduleCoeff Φ) a).asHom ≫ coeffMap β =
        coeffMap β ≫ End.asHom (act a) := by
    ext
    apply_rules [up_inj.mpr, LinearMap.map_smul]
  exact pull_hom_covariant h_short h_short' ⟨coeffMap β, coeffMap β, γ, h_linear.symm, h_comm⟩ α

/-- The adic step. Let `α : N' ⟶ φ ⋙ N`, let `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0` be exact
with first maps multiplication by `a`, and let `β : φ ⋙ Φ ⟶ Φ'` induce `γ : φ ⋙ G ⟶ G'` on the
quotients (`β` followed by `q'` equals `q` followed by `γ`); with `α`, these induce comparison maps
`Hⁿ(N, Φ) → Hⁿ(N', Φ')` and `Hⁿ(N, G) → Hⁿ(N', G')`. Assume every `Hⁿ(N', Φ')` is derived
`a`-complete, and `Hⁿ(N, Φ)` is derived `a`-complete whenever the kernel of the degree-`n`
comparison map for `β` is `a`-divisible. If the comparison maps for `γ` are bijective in every
degree `n`, then so are those for `β`. -/
lemma Comparison.IsBijective.of_mod {q' : moduleCoeff Φ' ⟶ G'} {γ : φ ⋙ G ⟶ G'}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : coeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (h_source : ∀ n : ℕ,
      IsSMulDivisible (pullₗ β α n).ker a → IsDerivedComplete a (H N (moduleCoeff Φ) n))
    (h_target : ∀ n : ℕ, IsDerivedComplete a (H N' (moduleCoeff Φ') n))
    (hγ : (of φ γ).IsBijective α) :
    (ofModuleHom φ β).IsBijective α := by
  obtain ⟨zero_comp, h_short⟩ := h_exact
  obtain ⟨zero_comp', h_short'⟩ := h_exact'
  -- Compare the long exact sequences of `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0`.
  have ladder : (LongExactSeq.covariant h_short N).Hom (LongExactSeq.covariant h_short' N')
      ((ofModuleHom φ β).pull α) ((ofModuleHom φ β).pull α) ((of φ γ).pull α) :=
    pull_hom_covariant_mod h_short h_short' h_comm
  -- The kernel is `a`-divisible, as the comparison mod `a` is injective in degree `n` and
  -- surjective in degree `n - 1`.
  have ker_div (n : ℕ) : IsSMulDivisible (pullₗ β α n).ker a := fun b ↦ by
    -- In the rotated sequences the map `g` is multiplication by `a`, so lifting `b` in the kernel
    -- writes it as `a` times an element of the kernel.
    obtain ⟨z, hz_ker, hz⟩ := ladder.exists_mem_ker_of_bijective hγ n b.prop
    exact ⟨⟨z, hz_ker⟩, Subtype.ext hz⟩
  have complete (n : ℕ) : IsDerivedComplete a (H N (moduleCoeff Φ) n) := h_source n (ker_div n)
  -- The kernel is a divisible submodule of a complete module, hence zero.
  have inj (n : ℕ) : Injective (pullₗ β α n) := (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (complete n).eq_zero_of_mem_of_isSMulDivisible (ker_div n) hx
  -- The comparison is onto mod `a`, by injectivity in degree `n + 1`; approximate.
  have surj_mod (n : ℕ) (y : H N' (moduleCoeff Φ') n) :
      ∃ (x : H N (moduleCoeff Φ) n) (z : H N' (moduleCoeff Φ') n), y = pullₗ β α n x + a • z := by
    -- lift a preimage `w` of the reduction of `y` with the ladder, whose `f` is multiplication
    -- by `a`
    obtain ⟨w, hw⟩ := (hγ n).surjective ((LongExactSeq.covariant h_short' N').g n y)
    obtain ⟨x, ⟨z, hz⟩, -⟩ := ladder.exists_preimage_mod_f (inj (n + 1)) y w hw
    exact ⟨x, z, hz⟩
  exact fun n ↦ ⟨inj n,
    (h_target n).exists_apply_eq_of_approx (complete n) (pullₗ β α n) (fun y ↦ y) (surj_mod n)⟩

/-! ### p-adic completion of algebras and modules -/

/-- A `p`-torsion-free, `p`-adically complete algebra (`IsCompleteTorsionFree B`, with fields
`complete` and `regular`) is derived `p`-complete. Here `p` is the prime fixed by `ThePrime p`. -/
lemma IsCompleteTorsionFree.isDerivedComplete [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsDerivedComplete (p : S) B :=
  .of_isAdicComplete (isAdicComplete_over_base hB.complete)

/-- The prime `p` acts regularly by scalar multiplication on complete torsion-free algebras. -/
lemma IsCompleteTorsionFree.isSMulRegular_natCast [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsSMulRegular B (p : S) :=
  fun _ _ hxy ↦ hB.regular (mod_cast hxy)

open AdicCompletion Adic Submodule.Quotient LinearMap IsScalarTower Comparison LinearEquiv

/-- The linear map `j` induces a bijection of the `p`-adic completions. -/
abbrev IsCompletionBijective (p : ℕ) (j : X →ₗ[W] E) : Prop :=
  Bijective (AdicCompletion.map (span {(p : W)}) j)

/-- An algebra map that is onto modulo `p` and injective modulo every power of `p` is bijective
on the `p`-adic completions. -/
lemma IsCompletionBijective.of_dvd_sub_of_pow_dvd {B' : Type*} [CommRing B'] [Algebra S B']
    (κ : B →ₐ[S] B') (h_approx : ∀ y : B', ∃ x : B, (p : B') ∣ y - κ x)
    (h_dvd : ∀ (n : ℕ) (x : B), (p : B') ^ n ∣ κ x → (p : B) ^ n ∣ x) :
    IsCompletionBijective p κ.toLinearMap := by
  -- modulo each `p ^ n`, `κ` is injective
  have h_inj (n : ℕ) : Function.Injective (κ.toLinearMap.reduceModIdeal (span {(p : S)} ^ n)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨b⟩
    simpa [quot_mk_eq_mk, span_singleton_pow, mem_span_singleton, Ideal.map_span] using h_dvd n b
  refine ⟨fun x y e ↦ AdicCompletion.ext fun n ↦ h_inj n (congrArg (fun z ↦ z.val n) e :),
    map_surjective_of_mkQ_comp_surjective ?_⟩
  -- modulo `p`, `κ` is onto
  rintro ⟨b'⟩
  simpa [quot_mk_eq_mk, Submodule.Quotient.eq, mem_span_singleton, dvd_sub_comm, Ideal.map_span]
    using h_approx b'

/-- Every element of the `p`-adic completion of `B` is congruent modulo `p` to the image of an
element of `B`. -/
private lemma exists_dvd_sub_algebraMap (y : PrincipalCompletion B p) :
    ∃ x : B, (p : PrincipalCompletion B p) ∣ y - algebraMap B (PrincipalCompletion B p) x := by
  obtain ⟨x, hx⟩ := exists_approx y 1
  -- the coercion of `x` into the completion is, by definition, the algebra map
  exact ⟨x, by simpa using hx⟩

/-- The map from `B` to its `p`-adic completion `PrincipalCompletion B p` is bijective on the
`p`-adic completions. -/
lemma isCompletionBijective_completion :
    IsCompletionBijective p (toAlgHom S B (PrincipalCompletion B p)).toLinearMap :=
  .of_dvd_sub_of_pow_dvd _ exists_dvd_sub_algebraMap fun _ _ ↦ pow_dvd_iff.mp

/-- If `j : X → E` is bijective on the `p`-adic completions, every linear map from `X` to a
`p`-adically complete module extends uniquely along `j`. -/
lemma IsCompletionBijective.linearMap_comp_bijective {j : X →ₗ[W] E}
    (h_bij : IsCompletionBijective p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
    Bijective fun f : E →ₗ[W] Y ↦ f ∘ₗ j := by
  -- The inverse extends `g`: map `E` to its completion, identify that with the completion of `X`
  -- by `h_bij`, apply the completion of `g`, and use that `Y` is its own completion.
  let I : Ideal W := span {(p : W)}
  let extend (g : X →ₗ[W] Y) : E →ₗ[W] Y :=
    (ofLinearEquiv I Y).symm.toLinearMap ∘ₗ
      (AdicCompletion.map I g ∘ₗ (ofBijective _ h_bij).symm.toLinearMap).restrictScalars W ∘ₗ of I E
  refine bijective_iff_has_inverse.mpr ⟨extend, fun f ↦ ?_, fun g ↦ ?_⟩
  · ext y
    simp [extend, I, ← map_of, ← AdicCompletion.map_comp_apply, symm_apply_eq]
  · ext x
    simp [extend, I, ← map_of, symm_apply_eq]

/-- A reduction modulo `p` of the `p`-adic completion of `B` restricts to a reduction modulo `p`
of `B`. -/
lemma IsReductionMod.comp_algebraMap {q : PrincipalCompletion B p →+ X}
    (h_red : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B (PrincipalCompletion B p)).toAddMonoidHom) := by
  obtain ⟨h_surj, h_exact⟩ : Surjective q ∧ Exact (fun x ↦ p • x) q := h_red
  refine ⟨h_surj.forall.mpr fun y ↦ ?_, fun x ↦ ?_⟩
  · -- `y` is an element of `B` plus a multiple of `p`, which `q` kills
    obtain ⟨x, z, hz⟩ := exists_dvd_sub_algebraMap y
    have hq : q (p * z) = 0 := (h_exact _).mpr ⟨z, nsmul_eq_mul p z⟩
    exact ⟨x, by simp [eq_add_of_sub_eq hz, hq]⟩
  · -- `p` divides `x` in the completion exactly when it does in `B`
    simpa [h_exact _, dvd_def, eq_comm] using pow_dvd_iff (π := (p : B)) (n := 1) (y := x)

/-- Completed base change. Let `W` be a discrete valuation ring, `p` a prime number, `S` a flat
`W`-algebra, `Θ` a functor to `W`-algebras and `X` a functor to `S`-algebras. Assume that `W`,
`S`, every `Θ A` and every `X A` are `p`-torsion-free and `p`-complete, and that the cohomology
of `N` commutes with flat base change. Let `j : S ⊗ Θ ⟶ X` be bijective modulo `p`, and let
`Hⁿ(N, Θ)` have finite rank over `W` whenever the kernel of `Hⁿ(j)` is `p`-divisible. Then
`Hⁿ(j) : Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is bijective for all `n`. -/
lemma HasFlatBaseChange.isBijective_of_isReductionMod [ThePrime p]
    [IsDomain W] [IsDiscreteValuationRing W]
    [Module.Flat W S] {Θ : C ⥤ CommAlg W} {X : C ⥤ CommAlg S} (hN : HasFlatBaseChange N)
    (hW : IsCompleteTorsionFree W) (hS : IsCompleteTorsionFree S)
    (hΘ : ∀ A : C, IsCompleteTorsionFree (Θ.obj A))
    (j : 𝟭 C ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X)
    (h_rank : ∀ n : ℕ, IsSMulDivisible (pullₗ j (𝟙 N) n).ker (p : S) →
      Module.rank W (H N (moduleCoeff (asModules Θ)) n) < Cardinal.aleph0)
    (hX : ∀ A : C, IsCompleteTorsionFree (X.obj A))
    -- `j` is bijective mod `p`: it carries a reduction mod `p` back to a reduction mod `p`
    (hj : ∀ (A : C) {Y : Type} [AddCommGroup Y] (q : X.obj A →+ Y),
      IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) :
    (ofModuleHom (𝟭 C) j).IsBijective (𝟙 N) := by
  -- Apply `Comparison.IsBijective.of_mod` with `a = p`. Both `S ⊗ Θ` and `X` are
  -- `p`-torsion-free, and both reduce mod `p` to the same functor, `X` mod `p`.
  let modp : ModuleCat S ⥤ ModuleCat S :=
    { obj M := ModuleCat.of S (QuotSMulTop (p : S) M)
      map f := ofHom (QuotSMulTop.map (p : S) f.hom) }
  let reduce : 𝟭 (ModuleCat S) ⟶ modp := { app _ := ↟(Submodule.mkQ _) }
  let q : asModules X ⟶ asModules X ⋙ modp := (asModules X).whiskerLeft reduce
  have isMod_q (A : C) : IsReductionMod p (q.app A).hom.toAddMonoidHom := by
    -- `q.app A` is the quotient map by `p`, and `p • x = (p : S) • x`
    refine ⟨Submodule.mkQ_surjective _, ?_⟩
    have h_exact_mkQ : Exact (fun x : X.obj A ↦ (p : S) • x) (q.app A).hom.toAddMonoidHom :=
      exact_lsmul_mkQ_smul_top (X.obj A) (p : S)
    simpa [← Nat.cast_smul_eq_nsmul S] using h_exact_mkQ
  have reg_ten (A : C) : IsSMulRegular (S ⊗[W] Θ.obj A) p := fun _ _ e ↦
    (hΘ A).isSMulRegular_natCast.lTensor S (mod_cast e)
  have h_exact_source : ModShortExact (p : S) (coeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isReductionMod reg_ten fun A ↦ hj A _ (isMod_q A)
  have h_exact_target : ModShortExact (p : S) (coeffMap q) :=
    modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (hX A).regular) isMod_q
  -- mod `p` both sides are `X` mod `p` and the comparison is the identity
  refine .of_mod (q := coeffMap (j ≫ q)) (q' := coeffMap q) h_exact_source h_exact_target rfl
    (fun n h_div ↦ ?_) (.cohomology (fun A ↦ (hX A).isDerivedComplete) N)
    (IsCohomEquiv.of_isIso (𝟙 N)).bij
  -- The source is `S ⊗ Hⁿ(N, Θ)` by flat base change, and `Hⁿ(N, Θ)` is complete of finite rank.
  have h_ten : IsDerivedComplete (p : S) (S ⊗[W] H N (moduleCoeff (asModules Θ)) n) := by
    simpa using IsDerivedComplete.baseChange
      (.cohomology (fun A ↦ (hΘ A).isDerivedComplete) N n) hW.isDerivedComplete
      (mod_cast hS.isDerivedComplete) (h_rank n h_div)
  exact h_ten.congr (.ofBijective _ (hN W S S (asModules Θ) n))

variable (S p)

/-- The natural transformation from the identity functor on commutative S-algebras to the p-adic
completion functor, given by the canonical map from B to its completion. -/
def algCompletion.of : 𝟭 (CommAlg S) ⟶ algCompletion S p where
  app B := CommAlgCat.ofHom (toAlgHom S B (PrincipalCompletion B p))
  naturality := by
    delta algCompletion
    aesop

/-- The functor sending an S-module to its p-adic completion. -/
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  CategoryTheory.Functor.mk _ fun f ↦
    ofHom (LinearMap.restrictScalars S (AdicCompletion.map (span {↑p}) f.hom'))

/-- The `p`-adic completion functor on `S`-modules is additive. -/
instance : (moduleCompletion S p).Additive := ⟨hom_ext (map_ext'' _ rfl)⟩

/-- For commutative S-algebras B, the p-adic completion of the S-module B is naturally
isomorphic to the S-module underlying the p-adic completion of the algebra B. -/
def moduleCompletionIso :
    asModules (𝟭 (CommAlg S)) ⋙ moduleCompletion S p ≅ asModules (algCompletion S p) :=
  -- The map from `B` to its completion `PrincipalCompletion B p` is bijective on completions of
  -- modules,
  isoOfAppBijective (whiskerRight (whiskerRight (algCompletion.of S p) _) (moduleCompletion S p))
    (fun B ↦ isCompletionBijective_completion (B := B)) ≪≫
    -- and the complete module `PrincipalCompletion B p` is its own completion.
    Iso.symm
    (NatIso.ofComponents fun _ ↦
      (@ofLinearEquiv S _ _ _ _ _ (isAdicComplete_over_base Adic.isAdicComplete)).toModuleIso)

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

section CoefficientComparison

open CategoryTheory Functor

/-- Let `θ : Ψ ⋙ G ≅ M` be an isomorphism of coefficient functors. The comparison maps
`Hⁿ(N, G∘Ψ) → Hⁿ(N', G∘Ψ∘φ)` along `α : N' ⟶ φ ⋙ N`, with identity map `𝟙 (φ ⋙ Ψ)` of coefficients
(the statement `CoeffCompBijective (𝟙 (φ ⋙ Ψ)) α G`), are bijective for all `n` if and only if
restriction along `φ` with coefficients `M`, `Hⁿ(N, M) → Hⁿ(N', M∘φ)`, is bijective for all `n`. -/
lemma New.Variety.Comparison.coeffCompBijective_id_iff_restrict {C C' : Type 1} {D : Type*}
    {S : Type} [Category C] [Category C'] [Category D] [CommRing S] {φ : C' ⥤ C}
    {N : C ⥤ AddCommGrpCat}
    {N' : AbFunctor C'} {α : N' ⟶ φ ⋙ N} {Ψ : C ⥤ D} {G : D ⥤ ModuleCat S} {M : C ⥤ ModuleCat S}
    (θ : Ψ ⋙ G ≅ M) :
    CoeffCompBijective (S := S) (𝟙 (φ ⋙ Ψ)) α G ↔ (restrict φ (moduleCoeff M)).IsBijective α := by
  -- `θ` gives isomorphisms of coefficients on `C` and, through `φ`, on `C'`. Both comparison maps
  -- are identities, so they are compatible with these isomorphisms.
  let γ : (Ψ ⋙ G) ⋙ moduleCoeff (𝟭 (ModuleCat S)) ⟶ M ⋙ moduleCoeff (𝟭 (ModuleCat S)) :=
    whiskerRight θ.hom (moduleCoeff (𝟭 _))
  apply isBijective_iff_of_coeff_iso γ (φ.whiskerLeft γ)
  -- what is left is the compatibility of the two identity comparison maps with `γ`, componentwise
  aesop

end CoefficientComparison

end
