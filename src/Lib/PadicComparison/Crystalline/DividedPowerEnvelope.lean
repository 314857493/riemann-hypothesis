module

import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basis
public import Lib.PadicComparison.Completion
public import Lib.PadicComparison.ToricTower

/-!
# Divided power envelopes, lifts modulo divided powers, and one divided power variable

For a prime `p` (fixed by the class `New.ThePrime p`) and a `p`-torsion-free, `p`-adically
complete ring `S` (`New.Variety.IsCompleteTorsionFree`), `New.Variety.pdIdeal S` is the ideal of the
`x` with `n ! ∣ x ^ n` for all `n`. The file proves lifting results along `S → S ⧸ pdIdeal S`. It
then constructs the divided power envelope of a subset `J` of `T` and proves its universal property.
Finally it treats one divided power variable `z = t - v`.

## Main definitions and results

* `New.Variety.IsCompleteTorsionFree.monoidHom_lift_bijective`,
  `New.Variety.IsCompleteTorsionFree.existsUnique_witt_lift`: multiplicative maps from a perfect
  monoid, and ring maps from a perfect ring via its Witt vectors, lift uniquely from `S ⧸ pdIdeal S`
  to `S`.
* `New.Variety.IsCompletionBijective.comp_bijective`: maps to a `p`-complete ring extend uniquely
  along a map that is bijective modulo every power of `p` (`New.Variety.IsCompletionBijective`).
* `New.Variety.preEnvelope`, `New.Variety.Envelope`: adjoin the `x ^ n / n !`, `x ∈ J`, inside
  `T ⊗ ℚ`, then complete; `New.Variety.Envelope.existsUnique_lift` is the universal property.
* `New.Variety.exists_preEnvelope_basis`: if `T` has the `B`-basis `u a * v ^ n`, the uncompleted
  envelope of `z = t - v` has the basis `u a * z ^ n / n !`.
* `New.Variety.koszulExact_pd_line`: take an endomorphism `γ` that scales the unit `v` by `1 + q`
  with `p ^ 3 ∣ q`. It must also scale each `u a` with `a ≠ 0` by `1 + η` with `p * η ∣ q`, and
  `u 0 = 1`. Then the sequence `0 → B → E → E → 0` given by `γ - 1` is exact after a base change
  that inverts `q`. The proof uses a shift `S` of the basis such that `(γ - 1) S` is `q * v` times
  `1 - p W` for an endomorphism `W`.

Notions from other files:
* `New.Variety.CrysTest`: the category of `p`-torsion-free, `p`-adically complete `S`-algebras
  (`New.Variety.IsCompleteTorsionFree`); an object `E` is read as its underlying ring.
* `New.Variety.KoszulExact`: for a map `i` and an endomorphism `g`, the map `i` is injective, every
  fixed point of `g` lies in the image of `i`, and `z ↦ g z - z` is onto.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap` for sources.
-/

@[expose] public section

noncomputable section

/-! ## Lifts modulo divided powers and the divided power envelope -/

section DividedPowerEnvelope

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct
  WittVector IsScalarTower nonZeroDivisors AlgHom DFunLike

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

/-! ### Lifting modulo the divided power ideal -/

/-- For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
the ideal of elements with divided powers. -/
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p :=
  -- The `p`-th power of `x ∈ pdIdeal S` vanishes modulo `p`, because `p ∣ p ! ∣ x ^ p`.
  Ideal.Quotient.lift (pdIdeal S) ((frobenius _ p).comp (mk _)) fun _ hx ↦
    (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' le_rfl).natCast.trans (hx p))

/-- The `p`-th power of an element of the divided power ideal vanishes modulo `p`. -/
private lemma pow_mem_span_of_mem_pdIdeal {x : S} (hx : x ∈ pdIdeal S) :
    x ^ p ∈ span {(p : S)} :=
  TauCeti.pow_mem_span_natCast_of_mem_factorialDvdPowIdeal
    (TauCeti.mem_factorialDvdPowIdeal.mpr hx) hp.out.ne_zero

/-- In a `p`-torsion-free, `p`-complete ring `S`, `p` has divided powers: `n !` divides `p ^ n`. -/
lemma IsCompleteTorsionFree.p_mem_pdIdeal (h : IsCompleteTorsionFree S) : ↑p ∈ pdIdeal S :=
  TauCeti.mem_factorialDvdPowIdeal.mp <| TauCeti.natCast_mem_factorialDvdPowIdeal
    (h.complete.le_jacobson _ (mem_span_singleton_self _))

/-- If `S` is `p`-torsion-free and `p`-complete, the quotient map `S → S ⧸ pdIdeal S` is a local
homomorphism: an element whose class is a unit is a unit. -/
lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk (h : IsCompleteTorsionFree S) :
    IsLocalHom (pdQuotientMk S) :=
  isLocalHom_of_le_jacobson fun _ hx ↦
    TauCeti.factorialDvdPowIdeal_le_jacobson hp.out.ne_zero
      (h.complete.le_jacobson _ (mem_span_singleton_self _))
      (TauCeti.mem_factorialDvdPowIdeal.mpr hx)

/-- Let `S` be `p`-torsion-free and `p`-complete, and `M` a commutative monoid on which `x ↦ x ^ p`
is bijective. Composition with the quotient map `S → S ⧸ pdIdeal S` is a bijection from `M →* S`
to `M →* S ⧸ pdIdeal S`. -/
lemma IsCompleteTorsionFree.monoidHom_lift_bijective (h : IsCompleteTorsionFree S) :
    Bijective ((pdQuotientMk S).toMonoidHom.comp : (M →* S) → (M →* S ⧸ pdIdeal S)) := by
  have : IsAdicComplete (span {(p : S)}) S := h.complete
  exact IsAdicComplete.bijective_mk_comp_monoidHom (I := span {(p : S)}) h.p_mem_pdIdeal
    ((span_singleton_le_iff_mem _).mpr h.p_mem_pdIdeal) fun _ ↦ pow_mem_span_of_mem_pdIdeal

/-- Let `S` be `p`-torsion-free and `p`-complete, and `b` a perfect ring with `p = 0`. Each ring
map `f : b → S ⧸ pdIdeal S` has a unique lift `g : W(b) → S`: the class of `g x` modulo
`pdIdeal S` is `f` of the zeroth Witt coefficient of `x`, for every Witt vector `x`. -/
lemma IsCompleteTorsionFree.existsUnique_witt_lift (h : IsCompleteTorsionFree S) {b : Type*}
    [CommRing b] [PerfectRing b p] (hp_zero : (p : b) = 0) (f : b →+* S ⧸ pdIdeal S) :
    ∃! g : WittVector p b →+* S, ∀ x : WittVector p b, pdQuotientMk S (g x) = f (x.coeff 0) := by
  have h_complete : IsAdicComplete (span {(p : S)}) S := h.complete
  by_cases! h_sub : Subsingleton S
  · -- Over the zero ring the constant map is the only ring map.
    use .mk' 1 ?_
    · simp [nontriviality, RingHom.ext_iff]
    · simp [nontriviality]
  have h_nontrivial : Nontrivial b := (frobModPd.comp f).domain_nontrivial
  have h_charP : CharP b p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp_zero
  have h_span : span {(p : S)} ≤ pdIdeal S := (span_singleton_le_iff_mem _).mpr h.p_mem_pdIdeal
  simpa only [RingHom.ext_iff, RingHom.comp_apply, constantCoeff_apply, pdQuotientMk] using
    TauCeti.WittVector.existsUnique_mk_comp_eq_comp_constantCoeff h_span
      (fun _ ↦ pow_mem_span_of_mem_pdIdeal) f

omit [ThePrime p] in
/-- If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X). -/
lemma IsCompletionBijective.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W)
    (hκ : IsCompletionBijective p κ.hom.toLinearMap) (hX : IsAdicComplete (span {(p : X)}) X) :
    Bijective (fun g : W ⟶ X ↦ κ ≫ g : (W ⟶ X) → (C ⟶ X)) := by
  -- Linear maps extend uniquely (`IsCompletionBijective.linearMap_comp_bijective`); uniqueness
  -- makes the extension multiplicative.
  have hX_base : IsAdicComplete (span {(p : S)}) X := isAdicComplete_over_base (S := S) hX
  obtain ⟨h_inj, h_surj⟩ := hκ.linearMap_comp_bijective (Y := X)
  refine ⟨fun f g hfg ↦ hom_ext (AlgHom.toLinearMap_injective (h_inj ?_)), fun f ↦ ?_⟩
  · exact congrArg (fun u : C ⟶ X ↦ u.hom.toLinearMap) hfg
  obtain ⟨G, hG⟩ := h_surj f.hom.toLinearMap
  have hGκ (t : C) : G (κ t) = f t := LinearMap.congr_fun hG t
  -- `y ↦ G (x * y)` and `y ↦ G x * G y` are linear, so agree if they do on the image of `κ`.
  have h_mul_of_image (x : W) (hx : ∀ t : C, G (x * κ t) = G x * G (κ t)) (y : W) :
      G (x * y) = G x * G y :=
    have h_lin : G ∘ₗ .mulLeft S x = .mulLeft S (G x) ∘ₗ G := h_inj (LinearMap.ext hx)
    LinearMap.congr_fun h_lin y
  -- Use this twice: first for a left factor in the image of `κ`, then for any left factor.
  have h_image (t u : C) : G (κ t * κ u) = G (κ t) * G (κ u) := by simp only [← map_mul, hGκ]
  have hG_mul_left (t : C) : ∀ y : W, G (κ t * y) = G (κ t) * G y :=
    h_mul_of_image (κ t) (h_image t)
  have h_right (x : W) (t : C) : G (x * κ t) = G x * G (κ t) := by
    rw [mul_comm, hG_mul_left, mul_comm]
  have hG_mul (x y : W) : G (x * y) = G x * G y := h_mul_of_image x (h_right x) y
  have hG_one : G 1 = 1 := by simpa using hGκ 1
  exact ⟨ofHom (.ofLinearMap G hG_one hG_mul), hom_ext (AlgHom.ext hGκ)⟩

/-- A test object is read as its underlying type. -/
instance : CoeSort (CrysTest S) Type := ⟨(·.obj)⟩

/-- A `p`-torsion-free `p`-complete algebra has no additive torsion: `n` divides `p ^ n` there. -/
instance : HasUniqueDiv E where
  nsmul_right_injective n hn x y hxy := by
    -- `n ∣ n ! ∣ p ^ n`, and `p ^ n` can be cancelled.
    obtain ⟨c, _⟩ : (n ! : E) ∣ p ^ n := E.property.p_mem_pdIdeal n
    have h_fact : ((n * (n - 1) ! : ℕ) : E) = (n ! : E) :=
      congrArg (Nat.cast : ℕ → E) (mul_factorial_pred hn)
    refine E.property.regular.pow n ?_
    grind

/-- In a `p`-torsion-free `p`-complete algebra `E`, `p` vanishes modulo `pdIdeal E`. -/
lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : E ⧸ pdIdeal E) = 0 :=
  eq_zero_iff_mem.mpr E.property.p_mem_pdIdeal

variable (S) (J : Set T)

/-! ### The divided power envelope -/

/-- For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
x in J and n ≥ 0. -/
def preEnvelope : Subalgebra T (T ⊗[ℤ] ℚ) := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n : ℕ)}

/-- The rational pre-envelope is the subalgebra generated by the same divided powers. -/
private lemma preEnvelope_eq_rationalPDPreEnvelope :
    preEnvelope J = TauCeti.rationalPDPreEnvelope T J :=
  (TauCeti.rationalPDPreEnvelope_def T J).symm

/-- The divided power envelope of T along J: the p-adic completion of `New.Variety.preEnvelope`, as
a p-torsion-free p-complete S-algebra. -/
abbrev Envelope : CrysTest S where
  obj := CommAlgCat.of S (PrincipalCompletion (preEnvelope J) p)
  property := isCompleteTorsionFree_completion fun x y hxy ↦ by
    -- `preEnvelope J` has no `p`-torsion because `p` is a unit of `T ⊗ ℚ`.
    have h_unit : IsUnit (includeRight (p : ℚ) : T ⊗[ℤ] ℚ) :=
      (isUnit_of_invertible _).map includeRight
    exact Subtype.ext (h_unit.mul_left_cancel (by simpa using congrArg Subtype.val hxy))

/-- Universal property of the envelope: an S-algebra map h from T to a p-torsion-free p-complete
S-algebra B that sends J into the elements with divided powers factors uniquely through the
canonical map from T to the envelope of J. -/
lemma Envelope.existsUnique_lift {B : CrysTest S} (h : T →ₐ[S] B.obj)
    (hJ : ∀ x ∈ J, h x ∈ pdIdeal B.obj) :
    ∃! g : Envelope S J ⟶ B, g.hom.hom.comp (toAlgHom S T (Envelope S J).obj) = h := by
  -- First extend to the rational divided power pre-envelope, then to its p-adic completion.
  obtain ⟨F, hF, hF_unique⟩ : ∃! F : preEnvelope J →ₐ[S] B.obj,
      F.comp (toAlgHom S T (preEnvelope J)) = h := by
    rw [preEnvelope_eq_rationalPDPreEnvelope]
    exact h.existsUnique_lift_rationalPDPreEnvelope fun x hx ↦
      TauCeti.mem_factorialDvdPowIdeal.mpr (hJ x hx)
  let κ := ofHom (toAlgHom S (preEnvelope J) (Envelope S J).obj)
  obtain ⟨G, hG, hG_unique⟩ :=
    (isCompletionBijective_completion.comp_bijective κ B.property.complete).existsUnique (ofHom F)
  refine ⟨⟨G⟩, AlgHom.ext fun t ↦ ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom hG (algebraMap T (preEnvelope J) t)).trans
      (DFunLike.congr_fun hF t)
  · -- Any other lift agrees on the pre-envelope, hence on its completion.
    rintro ⟨G'⟩ hG'
    exact congrArg _ (hG_unique G' (hom_ext (hF_unique (κ ≫ G').hom hG')))

/-- For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
lies in the ideal 𝔡(E) = `New.Variety.pdIdeal` E: n! divides its n-th power for every n. -/
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) :
    algebraMap T (Envelope S J) x ∈ pdIdeal (Envelope S J) := by
  apply pdIdeal_le_comap (algebraMap (preEnvelope J) _)
  change algebraMap T (preEnvelope J) x ∈ pdIdeal (preEnvelope J)
  rw [preEnvelope_eq_rationalPDPreEnvelope]
  exact TauCeti.mem_factorialDvdPowIdeal.mp
    (TauCeti.rationalPDPreEnvelope.algebraMap_mem_factorialDvdPowIdeal hx)

end New.Variety

end DividedPowerEnvelope

/-! ## A basis of the envelope of one element and exactness of γ − 1 -/

section DividedPowerLine

open Module Submodule Nat Polynomial Function Set Algebra LinearMap TensorProduct algebraMap

namespace New.Variety

variable {p : ℕ} [ThePrime p] {A : Type} [CommRing A] (B : CrysTest A)
  {T I : Type*} [CommRing T] [Algebra B T]

/-- Let B be a p-torsion-free, p-adically complete A-algebra (`New.Variety.CrysTest`), T a
B-algebra with a B-basis b indexed by I × ℕ with b(a, n) = u a * v ^ n, and z = t − v with t in B.
Then the subalgebra `New.Variety.preEnvelope {z}` of T ⊗ ℚ, generated over T by the z ^ n / n!,
contains elements y n with z ^ n = n! * y n, and the u a * y n form a B-basis c of it. -/
lemma exists_preEnvelope_basis (z : T) (b : Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : t - v = z) :
    ∃ (y : ℕ → preEnvelope {z}) (c : Basis (I × ℕ) B (preEnvelope {z})),
      -- (a) the basis consists of the `u a * y n`
      (∀ (a : I) (n : ℕ), c (a, n) = u a * y n) ∧
      -- (b) the `y n` are the divided powers of `z`
      ∀ n : ℕ, z ^ n = n ! * y n := by
  rw [preEnvelope_eq_rationalPDPreEnvelope]
  exact ⟨fun n ↦ TauCeti.rationalPDPreEnvelope.dpowGen (Set.mem_singleton z) n,
    TauCeti.rationalPDPreEnvelope.basisOfShift b u z hb hz,
    TauCeti.rationalPDPreEnvelope.basisOfShift_apply b u z hb hz,
    fun n ↦ (TauCeti.rationalPDPreEnvelope.factorial_mul_dpowGen (Set.mem_singleton z) n).symm⟩

/-- If the B-algebra E is p-torsion-free and p-adically complete, then 1 − p • W is bijective for
every B-linear endomorphism W of E. -/
lemma IsCompleteTorsionFree.bijective_one_sub_smul {E : Type} [CommRing E] [Algebra B E]
    (hE : IsCompleteTorsionFree E) (W : End B E) :
    Bijective (1 - (p : B) • W : End B E) := by
  refine ⟨fun x z hxz ↦ ?_, fun x ↦ ?_⟩
  · -- the sequences `W ^ i x` and `W ^ i z` have the same image under the injective map
    -- `shiftDiff E p : (x i) ↦ (x i - p • x (i + 1))`
    have h_shift :
        shiftDiff E (p : B) (fun i ↦ W^[i] x) = shiftDiff E (p : B) (fun i ↦ W^[i] z) := by
      funext i
      simpa [shiftDiff, ← pow_apply_eq_iterate, pow_add] using congrArg (W^[i]) hxz
    exact congrFun (hE.isDerivedComplete.injective h_shift) 0
  · -- every `x` is in the image modulo `p`: `x = (1 - p W) x + p W x`
    exact hE.isDerivedComplete.exists_apply_eq_of_approx hE.isDerivedComplete (1 - (p : B) • W)
      (fun x ↦ x) (fun x ↦ ⟨x, W x, by simp⟩) x

/-- A criterion for Koszul exactness (`New.Variety.KoszulExact`) of a linear map `i` and an
endomorphism `g` with `g ∘ i = i`: it suffices that `i` has a left inverse, that `g ∘ S - S` is
bijective for some `S`, and that `i ∘ ρ - V = S ∘ G` for some `ρ`, `G` and some bijective `V`. -/
lemma koszulExact_of_bijective_comp_sub {R M N : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {i : M →ₗ[R] N} {g : N →ₗ[R] N} {κ ρ : N →ₗ[R] M}
    {S G V : N →ₗ[R] N} (hκ : κ ∘ₗ i = .id) (hg : g ∘ₗ i = i) (hS : Bijective (g ∘ₗ S - S))
    (hV : Bijective V) (hG : i ∘ₗ ρ - V = S ∘ₗ G) : KoszulExact i g := by
  refine ⟨LeftInverse.injective (g := κ) fun x ↦ LinearMap.congr_fun hκ x,
    fun z hz ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hV.surjective z
    have hx : S (G x) = i (ρ x) - V x := (LinearMap.congr_fun hG x).symm
    have hm : g (i (ρ x)) = i (ρ x) := LinearMap.congr_fun hg _
    have hG_zero : G x = 0 := hS.injective (by simp [hx, hm, hz.eq])
    exact ⟨ρ x, sub_eq_zero.mp (by simpa [hG_zero] using hx.symm)⟩
  · obtain ⟨x, hx⟩ := hS.surjective z
    exact ⟨S x, hx⟩

/-- Let `y n = (t - v) ^ n / n !` in `E`, and let the `B`-algebra map `γ` scale `v` by
`p ^ 3 * d + 1`. Then there is a polynomial `P` over `E` (standing for
`(t - v + p X) ^ (n + 1) / (n + 1)!`) whose value at `0` is `y (n + 1)`, whose derivative at `0` is
`p * y n`, and whose value at `p ^ 2 * (-d • v)` is `γ (y (n + 1))`. -/
private lemma exists_dividedPower_poly_eval_eq (E : CrysTest A) [Algebra B E] {y : ℕ → E}
    {v : E.obj} {t : B.obj} {d : A} (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n)
    (γ : E →ₐ[B] E) (hγv : γ v = ((p : A) ^ 3 * d + 1) • v) (n : ℕ) :
    ∃ P : E[X], P.eval 0 = y (n + 1) ∧ (derivative P).eval 0 = p * y n ∧
      P.eval ((p : E) ^ 2 * (-d • v)) = γ (y (n + 1)) := by
  let x : E := algebraMap B E t - v
  let z : E := -d • v
  have h_mem_pd : C x + X • C (p : E) ∈ pdIdeal E[X] :=
    (pdIdeal _).add_mem (pdIdeal_le_comap C fun k ↦ ⟨_, hy k⟩)
      (smul_mem _ X (pdIdeal_le_comap C E.property.p_mem_pdIdeal))
  obtain ⟨P, hP⟩ : ((n + 1)! : E[X]) ∣ (C x + X * C (p : E)) ^ (n + 1) := h_mem_pd (n + 1)
  have h_reg : Function.Injective fun a : E.obj ↦ (n + 1)! • a :=
    nsmul_right_injective (M := E) (n + 1).factorial_ne_zero
  have h_eval_zero : P.eval 0 = y (n + 1) :=
    h_reg (by simpa [x, hy] using (congrArg (Polynomial.eval 0) hP).symm)
  have h_deriv_zero : (derivative P).eval 0 = p * y n := by
    have h_deriv : (n + 1) * (n ! * y n) * p = (n + 1)! * (derivative P).eval 0 := by
      simpa [derivative_pow, x, hy] using congrArg (fun Q : E[X] ↦ (derivative Q).eval 0) hP
    apply h_reg
    push_cast [nsmul_eq_mul, factorial_succ] at h_deriv ⊢
    linear_combination -h_deriv
  have h_eval_pt : P.eval (p ^ 2 * z) = γ (y (n + 1)) := by
    have h₁ : (x + p ^ 2 * z * p) ^ (n + 1) = (n + 1)! * P.eval (p ^ 2 * z) := by
      simpa using congrArg (Polynomial.eval (p ^ 2 * z)) hP
    have hγx : γ (algebraMap B E t - v) = x + p ^ 3 * z := by
      simp [x, z, hγv, smul_def']
      ring
    have h₂ : (x + p ^ 3 * z) ^ (n + 1) = (n + 1)! * γ (y (n + 1)) := by
      simpa [hγx] using congrArg γ (hy (n + 1))
    apply h_reg
    linear_combination h₂ - h₁
  exact ⟨P, h_eval_zero, h_deriv_zero, h_eval_pt⟩

/-- Let `y n = (t - v) ^ n / n !` in `E`, and let the `B`-algebra map `γ` scale `v` by `q + 1`,
where `p ^ 3 ∣ q`. Then Taylor expansion of the divided powers gives
`γ (y (n + 1)) = y (n + 1) - q v (y n + p w)` for some `w`. -/
private lemma exists_algHom_dividedPower_succ_eq (E : CrysTest A) [Algebra B E] {y : ℕ → E}
    {v : E.obj} {t : B.obj} {q : A} (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n)
    (hq_dvd : (p : A) ^ 3 ∣ q) (γ : E →ₐ[B] E) (hγv : γ v = (q + 1) • v) (n : ℕ) :
    ∃ w : E, γ (y n.succ) = y n.succ - q • v * (y n + p • w) := by
  obtain ⟨d, hd⟩ := hq_dvd
  -- `γ` moves `t - v` by `-q • v`, a multiple of `p ^ 3`; Taylor expansion of
  -- `P = (t - v + p X) ^ (n + 1) / (n + 1)!` at `p ^ 2 * (-d • v)` gives `γ (y (n + 1))`.
  obtain ⟨P, h_eval_zero, h_deriv_zero, h_eval_pt⟩ :=
    exists_dividedPower_poly_eval_eq B E hy γ (hd ▸ hγv) n
  obtain ⟨k, hk⟩ := P.binomExpansion 0 ((p : E) ^ 2 * (-d • v))
  rw [zero_add, h_eval_pt, h_eval_zero, h_deriv_zero] at hk
  refine ⟨(-d • v) * k, ?_⟩
  simp only [Nat.succ_eq_add_one, hd, smul_def', map_mul, map_pow, map_natCast, map_neg] at hk ⊢
  linear_combination hk

/-- From `(t - v) ^ k = k ! * y k` in a commutative ring without additive torsion, dividing out
`n !` gives the divided-power recurrence `v * y n = t * y n - (n + 1) * y (n + 1)`. -/
private lemma mul_eq_sub_succ_mul_of_sub_pow_eq_factorial {R : Type*} [CommRing R] [HasUniqueDiv R]
    {y : ℕ → R} {t v : R} (hy : ∀ n : ℕ, (t - v) ^ n = n ! * y n) (n : ℕ) :
    v * y n = t * y n - (n + 1 : R) * y (n + 1) := by
  apply nsmul_right_injective (M := R) n.factorial_ne_zero
  have h_succ : (t - v) ^ (n + 1) = (n + 1) * n ! * y (n + 1) := by
    simpa [factorial] using hy n.succ
  have h_pow : (t - v) * (n ! * y n) = (n + 1) * n ! * y (n + 1) := by
    rw [← hy n, ← _root_.pow_succ', h_succ]
  simp only [nsmul_eq_mul]
  linear_combination -h_pow

/-- For a prime `p`, a commutative ring `A`, `p`-torsion-free, `p`-complete `A`-algebras `B` and
`E` with `E` a `B`-algebra, and a `B`-algebra `T` with `B`-basis `b` indexed by `I × ℕ` (with
`0 : I`), if `j : T → E` is `B`-linear and bijective on `p`-adic completions with
`j (b (a, n)) = u a * y n`, `u 0 = 1`, `(t - v) ^ n = n ! * y n` (`t ∈ B`, `v ∈ E`), and `q ∈ A`,
`η, c : I → A` satisfy `q = p * η a * c a` for `a ≠ 0`, then `y 0 = 1`, restricting a `B`-linear
endomorphism of `E` to `j (b (a, n))` is a bijection `End B E → (I × ℕ → E)`, and there exist a
`B`-linear left inverse `κ : E → B` of `Algebra.linearMap B E` and `B`-linear endomorphisms `S`,
`G` of `E`. Specifically, `S` sends `j (b (0, n))` to `-y (n + 1)` and scales `j (b (a, n))`
(`a ≠ 0`) by `p * c a • v`, and `Algebra.linearMap B E ∘ (q • t • κ) - q • v • 1 = S ∘ G`. -/
private lemma exists_shift_pd_line_factor (E : CrysTest A) [Algebra B E] [IsScalarTower A B E]
    [Zero I] {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E} (hj : IsCompletionBijective p j) {u : I → E}
    {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A} {η c : I → A}
    (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hu_zero : u 0 = 1)
    (hη : ∀ a : I, a ≠ 0 → q = p * η a * c a) :
    y 0 = 1 ∧
      Bijective (fun (f : End B E) (k : I × ℕ) ↦ f (j (b k))) ∧
      ∃ (κ : E →ₗ[B] B) (S G : End B E), κ ∘ₗ Algebra.linearMap B E = .id ∧
        (∀ n : ℕ, S (j (b (0, n))) = -y n.succ) ∧
        (∀ (a : I) (n : ℕ), a ≠ 0 → S (j (b (a, n))) = p * c a • v * j (b (a, n))) ∧
        Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G := by
  classical
  -- the completeness instances that `hj.linearMap_comp_bijective` needs below
  have hE_complete : IsAdicComplete (Ideal.span {(p : B)}) E :=
    isAdicComplete_over_base E.property.complete
  have hB_complete : IsAdicComplete (Ideal.span {(p : B)}) B := B.property.complete
  have hy_zero : y 0 = 1 := by simpa using (hy 0).symm
  -- Linear maps from `T` to a complete module extend uniquely along `j`. `F g` is the endomorphism
  -- of `E` with the values `g` on the basis; `κ` is the coefficient of `u 0 * y 0 = 1`.
  have h_bij : Bijective (fun (f : End B E) (k : I × ℕ) ↦ f (j (b k))) :=
    (b.constr B).symm.bijective.comp hj.linearMap_comp_bijective
  choose F hF using h_bij.surjective
  replace hF (g : I × ℕ → E) (k : I × ℕ) : F g (j (b k)) = g k := congrFun (hF g) k
  obtain ⟨κ, hκ⟩ : ∃ κ : E →ₗ[B] B, ∀ x, κ (j x) = b.repr x (0, 0) := by
    simpa [LinearMap.ext_iff] using hj.linearMap_comp_bijective.surjective (b.coord (0, 0))
  let m : B →ₗ[B] E := Algebra.linearMap B E
  -- `S` sends `y n` to `-y (n + 1)` and multiplies `u a * y n` by `(q / η a) * v` for `a ≠ 0`.
  let S : End B E := F fun (a, n) ↦ if a = 0 then -y n.succ else p * c a • v * j (b (a, n))
  -- `G` is read off from the identity `hG` below.
  let G : End B E := F fun (a, n) ↦
    if a = 0 then
      -q • j ((n + 1 : B) • b (a, n) - match n with
        | 0 => 0
        | k + 1 => t • b (a, k))
    else -η a • j (b (a, n))
  have hκ_comp : κ ∘ₗ m = .id := by
    simpa [hb, hu_zero, hy_zero, m, LinearMap.ext_ring_iff] using hκ (b (0, 0))
  have hS_zero (n : ℕ) : S (j (b (0, n))) = -y n.succ := by simp [S, hF]
  have hS_ne (a : I) (n : ℕ) (ha : a ≠ 0) : S (j (b (a, n))) = p * c a • v * j (b (a, n)) := by
    simp [S, hF, ha]
  -- Checked on the basis: for `a = 0` this uses the divided-power recurrence
  -- `v * y n = t * y n - (n + 1) * y (n + 1)`; for `n = 0` the term `t` is supplied by `m`
  -- instead of `S`.
  have hG : m ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G := by
    refine h_bij.injective (funext fun (a, n) ↦ ?_)
    -- for `a = 0` the identity uses the recurrence from `hy`; for `a ≠ 0` it is a ring identity
    rcases n with _ | n <;> simp +zetaDelta [hF, hκ, apply_ite (F _)] <;> split_ifs with ha
    · have h_rec := mul_eq_sub_succ_mul_of_sub_pow_eq_factorial hy 0
      simp only [smul_def', ha, hb, hu_zero, hy_zero, Finsupp.single_eq_same, map_one, one_mul,
        mul_one, Nat.cast_zero, zero_add] at h_rec ⊢
      linear_combination -algebraMap A E q * h_rec
    · simp [smul_def', hη a, ha, hb, hy_zero]
      ring
    · have h_rec := mul_eq_sub_succ_mul_of_sub_pow_eq_factorial hy (n + 1)
      simp only [smul_def', ha, hb, hu_zero, one_mul, map_add, map_natCast, map_one, Nat.cast_add,
        Nat.cast_one] at h_rec ⊢
      linear_combination -algebraMap A E q * h_rec
    · simp [smul_def', hη a, ha, hb]
      ring
  exact ⟨hy_zero, h_bij, κ, S, G, hκ_comp, hS_zero, hS_ne, hG⟩

/-- Let `E` have the topological `B`-basis `u a * y n` (via `j`), where `y n = (t - v) ^ n / n !`
and `u 0 = 1`. Let `p ^ 3 ∣ q`, and let `γ` scale `v` by `q + 1` and each `u a` (`a ≠ 0`) by
`η + 1` with `p η ∣ q`. Then there are a left inverse `κ` of the structure map `m : B → E` and
endomorphisms `S`, `W`, `G` of `E` with `γ ∘ S - S = q v (1 - p W)` and
`m ∘ (q t κ) - q v = S ∘ G`. -/
private lemma exists_shift_pd_line (E : CrysTest A) [Algebra B E] [IsScalarTower A B E] [Zero I]
    {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E} (hj : IsCompletionBijective p j) {u : I → E}
    {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A} (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hu_zero : u 0 = 1)
    (hq_dvd : (p : A) ^ 3 ∣ q) (γ : E →ₐ[B] E) (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a : I, a ≠ 0 → ∃ η : A, γ (u a) = (η + 1) • u a ∧ p * η ∣ q) :
    ∃ (κ : E →ₗ[B] B) (S W G : End B E), κ ∘ₗ Algebra.linearMap B E = .id ∧
      γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W) ∧
      Algebra.linearMap B E ∘ₗ (q • t • κ) - q • v • (1 : End B E) = S ∘ₗ G := by
  classical
  choose w hw using exists_algHom_dividedPower_succ_eq B E hy hq_dvd γ hγv
  -- For `a ≠ 0`: `γ (u a) = (η a + 1) * u a` and `q = p * η a * c a`.
  choose! η hγu c hη using hγu
  obtain ⟨d, hd⟩ := hq_dvd
  obtain ⟨hy_zero, h_bij, κ, S, G, hκ_comp, hS_zero, hS_ne, hG⟩ :=
    exists_shift_pd_line_factor B E hj hb hy hu_zero hη
  -- `W` is read off from the identity `hS` below, extending its basis values along `j`.
  obtain ⟨W, hW⟩ := h_bij.surjective fun (a, n) ↦
    -(if a = 0 then w n
      else
        c a • γ (u a) * (y n - γ v * match n with
          | 0 => 0
          | k + 1 => y k + p • w k))
  -- Checked on the basis using `hw`, and `q = p * η a * c a` for `a ≠ 0`.
  have hS : γ.toLinearMap ∘ₗ S - S = q • v • (1 - (p : B) • W) := by
    refine h_bij.injective (funext fun (a, n) ↦ ?_)
    -- four cases, `n = 0` or not and `a = 0` or not, each an identity in the ring `E`
    rcases n with _ | n <;> by_cases ha : a = 0 <;> simp [ha, congrFun hW, hS_zero, hS_ne]
    · simp [smul_def', hw, hd, hy_zero, hb, hu_zero]
      ring
    · simp [smul_def', hη a, hb, hy_zero, hγv, ha, hγu]
      ring
    · simp [smul_def', hw, hd, hb, hu_zero]
      ring
    · simp [smul_def', hη a, hb, hγv, ha, hγu, hw]
      ring
  exact ⟨κ, S, W, G, hκ_comp, hS, hG⟩

/-- Let `B → E` be `p`-torsion-free, `p`-complete `A`-algebras, where `E` has the topological
`B`-basis `u a * y n` (via `j`), `y n = (t - v) ^ n / n !`, `v` a unit, `u 0 = 1`. Let `p ^ 3 ∣ q`
with `q` a unit in `K`, and let `γ` scale `v` by `q + 1` and each `u a` (`a ≠ 0`) by `η + 1` with
`p η ∣ q`. Then `K ⊗ B → K ⊗ E` and `γ` are Koszul-exact: injective, fixed points in the image,
`γ - 1` onto. `ULift` only moves the modules to universe `1`. -/
lemma koszulExact_pd_line {K : Type} [CommRing K] [Algebra A K] (E : CrysTest A) [Algebra B E]
    [IsScalarTower A B E] [Zero I] {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : IsCompletionBijective p j) {u : I → E} {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A}
    (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hv_unit : IsUnit v) (hu_zero : u 0 = 1)
    (hq_dvd : (p : A) ^ 3 ∣ q) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a : I, a ≠ 0 → ∃ η : A, γ (u a) = (η + 1) • u a ∧ p * η ∣ q) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by
  classical
  -- A shift `S` of the topological basis makes `(γ - 1) S = q v (1 - p W)`, which is bijective
  -- on `K ⊗ E`; and `q v x` lies in `B` plus the image of `S` for every `x`.
  obtain ⟨κ, S, W, G, hκ_comp, hS, hG⟩ :=
    exists_shift_pd_line B E hj hb hy hu_zero hq_dvd γ hγv hγu
  let m : B →ₗ[B] E := Algebra.linearMap B E
  have hγ_comp : γ.toLinearMap ∘ₗ m = m := by simp [m, LinearMap.ext_ring_iff]
  -- After base change `bc` to `K`, where `q` is a unit, the maps `q v (1 - p W')` are bijective,
  -- giving Koszul exactness of `m` and `γ`.
  let bc {M N : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
      [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N] (f : M →ₗ[B] N) :
      K ⊗[A] M →ₗ[K] K ⊗[A] N :=
    (f.restrictScalars A).baseChange K
  have h_bij (W' : End B E) : Bijective (bc (q • v • (1 - (p : B) • W'))) := by
    have h_comp : ⇑(bc (q • v • (1 - (p : B) • W'))) =
        (algebraMap A K q • ·) ∘ ⇑(bc (v • (1 - (p : B) • W'))) :=
      funext fun x ↦ by simp [bc]
    rw [h_comp]
    exact hq_unit.smul_bijective.comp (TensorProduct.map_bijective (f := 1) bijective_id
      (hv_unit.smul_bijective.comp (E.property.bijective_one_sub_smul B W')))
  have hκ' : bc κ ∘ₗ bc m = .id := by simpa [bc, baseChange_comp] using congrArg bc hκ_comp
  have hγ' : bc γ.toLinearMap ∘ₗ bc m = bc m := by
    simpa [bc, baseChange_comp] using congrArg bc hγ_comp
  have hS_bij : Bijective (bc γ.toLinearMap ∘ₗ bc S - bc S) := by
    have h_bij_S : Bijective (bc (γ.toLinearMap ∘ₗ S - S)) := by simpa [hS] using h_bij W
    simpa [bc, baseChange_comp, sub_eq_add_neg] using h_bij_S
  have hV_bij : Bijective (bc (q • v • (1 : End B E))) := by simpa using h_bij 0
  have hG' : bc m ∘ₗ bc (q • t • κ) - bc (q • v • (1 : End B E)) = bc S ∘ₗ bc G := by
    simpa [bc, baseChange_comp, sub_eq_add_neg] using congrArg bc hG
  have h_koszul : KoszulExact (bc m) (bc γ.toLinearMap) :=
    koszulExact_of_bijective_comp_sub hκ' hγ' hS_bij hV_bij hG'
  simpa [bc, m, KoszulExact, subset_def, IsFixedPt, Function.Injective, Surjective,
    ← ULift.down_inj] using h_koszul

end New.Variety

end DividedPowerLine

end
