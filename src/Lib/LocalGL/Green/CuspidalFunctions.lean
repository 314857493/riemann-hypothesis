module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Semisimple
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Lib.LocalGL.Green.HallAlgebra
import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products

Let `k` be a finite field. `New.Hall k` is the ring of functions on the similarity classes
`New.SimClass k` of endomorphisms over `k`, with the parabolic induction product. In it,
𝟙 = `New.Hall.constOne` is the constant function 1, μ = `New.Hall.moebius` is its inverse, and
C_η = `New.Hall.greenCuspidal k η`. The file proves that C_η is cuspidal, computes μ and C_η at
multiplication by a field generator, and writes the inner product of C_η with
B·μ as a mean over the units of a field extension.

## Main definitions and results

* `New.Hall.isSemisimple_of_moebius_ne_zero`: μ is a Möbius
  function on the lattice of stable subspaces, so it vanishes off semisimple classes.
* `New.Hall.greenCuspidal_mul_constOne`, `New.Hall.isCuspidal_greenCuspidal`: C_η ∗ 𝟙 = −β_η, and
  C_η is cuspidal.
* `New.greenCuspidal_simClassOf_eq_mul`: the value of `New.Hall.greenCuspidal k η` at the class of
  `g` depends on `η` only at the elements whose Frobenius orbit gives all eigenvalues of `g`.
* `New.rankInner_greenCuspidal_mulMoebius`: the inner product on GL_{[L:k]}(k) of C_η
  (`New.Hall.greenCuspidal`) with B·μ (`New.Hall.mulMoebius`) is the mean over z ∈ L^× of conj η(φz)
  times B at multiplication by z.

Notions from other files:
* `New.Hall.IsCuspidal`: F is cuspidal when its average over block triangular endomorphisms with
  diagonal blocks a, b vanishes whenever both a and b have nonzero dimension.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ of 𝟙, multiplied in the induction product by the constant
  function 𝟙.

## Relation to the literature

Known result: Brauer lift is a virtual character; cuspidal times Steinberg is induced from a torus.
Brauer induction is not used here. The character induced from the Coxeter torus is instead divided
by the Steinberg character, read as a Möbius function on semisimple classes compatibly with the
Galois action, and only the vanishing half of Crapo's theorem is used. Source: Green 1955, Thm 1; T.
A. Springer, Sém. Bourbaki 441 (1973/74), 1.1-1.7; R. Carter, Finite groups of Lie type (1985), for
Steinberg times a torus character; P. Hall's lemma, D. Krasula, arXiv 2403.05656, Lemma 23, and H.
Crapo's complementation theorem, for the vanishing of the Möbius number off semisimple modules.

See also `Lib.LocalGL.Green.TauFunctions`.
-/

@[expose] public section

/-! ## The inverse μ of 𝟙 and cuspidality of C_η -/

namespace New.Hall

open Module Finset StableSubspace Submodule LinearMap ComplexConjugate End Polynomial

variable {k V K : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {g : End k V} {o : SimClass k} (B : Hall k) [Field K] [Algebra k K] (η : K → ℂ)

/-! ### The inverse of the constant function -/

/-- `μ` is inverse to `New.Hall.constOne`; at `g` this reads: the sum of `μ (g|W)` over the stable
subspaces `W` is `1` in dimension `0` and `0` otherwise. -/
lemma moebius_mul_constOne : moebius * constOne = (1 : Hall k) := by grind [isUnit_constOne]

/-- At the class of `g`, the sum of `μ (g|W)` over the `g`-stable subspaces `W` is the value of the
unit `1` of `New.Hall k` at the class of `g`. -/
lemma sum_moebius_simClassOf_endOnSub :
    ∑ W : StableSubspace g, moebius (simClassOf W.endOnSub) = (1 : Hall k) (simClassOf g) := by
  rw [← moebius_mul_constOne]
  simp [mul_simClassOf, finsum_eq_sum_of_fintype]

private lemma hallEquiv_moebius :
    hallEquiv (moebius : Hall k) = TauCeti.HallAlgebra.moebius :=
  TauCeti.HallAlgebra.isUnit_constOne.mul_right_cancel <| by
    rw [TauCeti.HallAlgebra.moebius_mul_constOne, ← hallEquiv_constOne, ← hallEquiv_mul,
      moebius_mul_constOne, hallEquiv_one]

/-- An endomorphism at whose class `μ` does not vanish is semisimple. -/
lemma isSemisimple_of_moebius_ne_zero (h_mu_ne : moebius (simClassOf g) ≠ 0) : g.IsSemisimple := by
  apply Module.End.isSemisimple_of_moebius_ne_zero g
  rwa [← hallEquiv_moebius, hallEquiv_apply, simClassEquiv_symm_ofEnd]

/-- The Möbius value of an orbit of dimension 0 is 1. -/
@[simp]
lemma moebius_eq_one_of_dim_eq_zero (h_dim : o.dim = 0) : moebius o = 1 := by
  simpa [h_dim] using congrFun (moebius_mul_constOne (k := k)) o

/-- Let μ (`moebius`) be the inverse of the constant class function 1 for the parabolic-induction
product on similarity classes over the finite field k. For any class function `B`, the average of
the pointwise product `B μ` over the block triangular endomorphisms with diagonal blocks `a`, `b` is
`μ a * μ b * B (b ⊕ a)`. Here `b ⊕ a` is the block diagonal map of the chosen representatives of `b`
and `a`. -/
@[simp↓]
lemma blockAverage_mulMoebius (a b : SimClass k) :
    B.mulMoebius.blockAverage a b =
      moebius a * moebius b * B (simClassOf (b.out.snd.prodMap a.out.snd)) := by
  -- First `δ moebius = moebius ⊗ moebius` for `δ = blockAverage`: cancel the unit `constOne` in
  -- each of the two variables. By the Mackey formula `blockAverage_mul` and `δ 𝟙 = 𝟙 ⊗ 𝟙`, the left
  -- side becomes `δ (moebius * 𝟙) = δ 1`; this and the right side `(moebius * 𝟙) ⊗ (moebius * 𝟙)`
  -- are `1 ⊗ 1`.
  have delta_eq : blockAverage moebius a = moebius a • moebius := by
    refine isUnit_constOne.mul_right_cancel (ext fun _ y ↦ ?_)
    let F : Hall k := fun c ↦ (blockAverage moebius c * constOne : Hall k) (simClassOf y)
    let F' : Hall k := fun c ↦ (moebius c • moebius * constOne : Hall k) (simClassOf y)
    suffices key : F * constOne = F' * constOne from
      congrFun (isUnit_constOne.mul_right_cancel key) a
    ext _ x
    have h_one (c : SimClass k) : constOne.blockAverage c = constOne := by
      ext _ z; simp [blockAverage]
    have h_lhs : (F * constOne : Hall k) (simClassOf x) =
        (1 : Hall k).blockAverage (simClassOf x) (simClassOf y) := by
      have h_mackey := blockAverage_mul moebius constOne x y
      simp only [h_one, moebius_mul_constOne] at h_mackey
      simp [F, mul_simClassOf, finsum_eq_sum_of_fintype, h_mackey]
    have h_F' : F' = fun c ↦ moebius c * (1 : Hall k) (simClassOf y) := by
      ext c; simp [F', moebius_mul_constOne]
    rw [h_lhs, h_F']
    simp [blockAverage_simClassOf, ite_and, mul_simClassOf, finsum_eq_sum_of_fintype,
      sum_moebius_simClassOf_endOnSub]
  -- So it suffices that `B` agrees at a block triangular map and at `b ⊕ a` whenever `moebius` does
  -- not vanish at the former.
  have h_mu_ab : moebius a * moebius b = moebius.blockAverage a b := by simp [delta_eq]
  rw [h_mu_ab, blockAverage, blockAverage, mul_comm, ← finMean_const_mul]
  congr! 2 with x
  simp only [mul_eq_mul_right_iff, or_iff_not_imp_right]
  intro h_ne
  -- Then that map, say `g`, is semisimple, so the second factor has a stable complement `C`.
  have h_inv_prod : (⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤ ∈
      invtSubmodule (blockTriangularEnd a.out.snd b.out.snd x) := fun v ↦ by aesop
  obtain ⟨C, C_inv, hC⟩ : ∃ C : Submodule k ((Fin b.out.fst → k) × (Fin a.out.fst → k)),
      C ∈ invtSubmodule (blockTriangularEnd a.out.snd b.out.snd x) ∧
        IsCompl ((⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤) C :=
    isSemisimple_iff.mp (isSemisimple_of_moebius_ne_zero h_ne) _ h_inv_prod
  -- As `C` is stable, the projection `p` onto `⊥ × ⊤` along `C` satisfies `p ∘ g ∘ p = p ∘ g`.
  have proj_comm :
      projection _ C hC ∘ₗ blockTriangularEnd a.out.snd b.out.snd x ∘ₗ projection _ C hC =
      projection _ C hC ∘ₗ blockTriangularEnd a.out.snd b.out.snd x :=
    (isIdempotentElem_projection hC).ker_mem_invtSubmodule_iff.mp (by simpa using C_inv)
  have proj_mem : ∀ v, projection _ C hC v ∈ (⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤ :=
    projection_apply_mem hC
  -- The first coordinate, paired with the projection `p`, conjugates `g` to `b ⊕ a`.
  refine congrArg B (simClassOf_eq_of_equiv
    (.ofInjectiveEndo (.prod (fst k (Fin b.out.fst → k) (Fin a.out.fst → k))
      (snd k (Fin b.out.fst → k) (Fin a.out.fst → k) ∘ₗ projection _ _ hC)) ?_) ?_)
  · -- the map is injective
    refine (injective_iff_map_eq_zero _).mpr fun ⟨v₁, v₂⟩ hv ↦ ?_
    have hv₁ : v₁ = 0 := congrArg Prod.fst hv
    have hmem : (v₁, v₂) ∈ (⊥ : Submodule k (Fin b.out.fst → k)).prod ⊤ := ⟨hv₁, trivial⟩
    have hv₂ : v₂ = 0 := by
      simpa [projection_apply_of_mem_left hC hmem] using congrArg Prod.snd hv
    exact Prod.ext hv₁ hv₂
  · -- and it conjugates the block triangular map to `b ⊕ a`
    intro v
    have hp : projection _ C hC (blockTriangularEnd a.out.snd b.out.snd x v) =
        blockTriangularEnd a.out.snd b.out.snd x (projection _ C hC v) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← proj_comm]
      exact projection_apply_of_mem_left hC (h_inv_prod (proj_mem v))
    refine Prod.ext (by simp) ?_
    change (projection _ C hC (blockTriangularEnd a.out.snd b.out.snd x v)).2 =
      a.out.snd (projection _ C hC v).2
    rw [congrArg Prod.snd hp]
    simp [(Submodule.mem_bot k).mp (proj_mem v).1]

/-- `μ` takes real values: each value is its own complex conjugate. -/
@[simp]
lemma conj_moebius : ∀ c : SimClass k, conj (moebius c) = moebius c := by
  intro c; simpa [← hallEquiv_moebius] using TauCeti.HallAlgebra.conj_moebius (simClassEquiv c)

/-- Pointwise multiplication by the real-valued Möbius function can be moved from the first
argument of the rank inner product to the second. -/
lemma rankInner_mulMoebius_left (m : ℕ) (F H : Hall k) :
    rankInner m F.mulMoebius H = rankInner m F H.mulMoebius := by
  simp [rankInner, mul_right_comm, mul_assoc]

/-! ### The cuspidal function attached to `η` -/

private lemma hallEquiv_greenCuspidal :
    hallEquiv (greenCuspidal k η) = TauCeti.HallAlgebra.greenCuspidal K η := by
  have hβ : hallEquiv (brauerLift k η) = TauCeti.HallAlgebra.eigenvalueSum K η :=
    TauCeti.HallAlgebra.ext_ofEnd fun _ _ ↦ by simp
  rw [greenCuspidal, hallEquiv_mul, hallEquiv_constOne]
  exact (TauCeti.HallAlgebra.greenCuspidal_eq_mul_constOne K η fun _ ↦ by
    simp [mulMoebius, ← hβ, ← hallEquiv_moebius]).symm

/-- The induction product of `New.Hall.greenCuspidal k η` with the constant function
`New.Hall.constOne` is minus the eigenvalue sum `New.Hall.brauerLift k η`. -/
@[simp]
lemma greenCuspidal_mul_constOne : greenCuspidal k η * constOne = -brauerLift k η := by
  refine hallEquiv.injective ?_
  simp [hallEquiv_greenCuspidal, show hallEquiv (brauerLift k η) =
    TauCeti.HallAlgebra.eigenvalueSum K η from TauCeti.HallAlgebra.ext_ofEnd fun _ _ ↦ by simp]

/-- The value of `New.Hall.greenCuspidal k η` in dimension zero is zero. -/
lemma greenCuspidal_eq_zero_of_dim_lt_one (c : SimClass k) :
    c.dim < 1 → greenCuspidal k η c = 0 := by
      simp_all [eq_simClassOf_zero_of_dim_eq_zero, greenCuspidal]

/-- `New.Hall.greenCuspidal k η` is cuspidal: its block averages vanish when both blocks have
positive size. -/
lemma isCuspidal_greenCuspidal : (greenCuspidal k η).IsCuspidal := by
  let := Fintype.ofFinite k
  exact isCuspidal_iff_tauCeti.2 <| hallEquiv_greenCuspidal (k := k) η ▸
    TauCeti.HallAlgebra.isCuspidal_greenCuspidal K η

end New.Hall

namespace New

/-!
## Supports of cuspidal class functions

Idea: the Fitting decomposition for an irreducible factor of the characteristic polynomial makes all
block triangular maps with the two given diagonal blocks similar.
-/

section CuspidalSupport

open Polynomial Hall LinearMap Module Multiset Submodule StableSubspace

variable {k K V : Type*} [Field k] [Field K] [Algebra k K]
  (η η' : K → ℂ) [AddCommGroup V] [Module k V] [Module.Finite k V] {g : End k V}

variable [Finite k]

/-- Let k be a finite field, `q = |k|`, `d = finrank k V`, and let `greenCuspidal k η` be the class
function (β_η·μ) ∗ 𝟙, where β_η is the eigenvalue sum of η, μ is the inverse of the constant
function 𝟙 for the parabolic-induction product ∗, and β_η·μ is pointwise. Suppose `η'` is `a` times
`η` at every `z` in `K` with `z ^ q ^ d = z` whose Frobenius orbit `z, z ^ q, …, z ^ q ^ (d - 1)`
lists the eigenvalues of `g` in `K`. Then the value of `greenCuspidal` at the class of `g` for `η'`
is `a` times the value for `η`. -/
lemma greenCuspidal_simClassOf_eq_mul {a : ℂ}
    (h_scale : ∀ z : K,
      g.charpoly.aroots K =
        Multiset.map (fun i : ℕ ↦ z ^ Nat.card k ^ i) (Multiset.range (finrank k V)) →
      z ^ Nat.card k ^ finrank k V = z → a * η z = η' z) :
    greenCuspidal k η' (simClassOf g) = a * greenCuspidal k η (simClassOf g) := by
  let := Fintype.ofFinite k
  simpa [← hallEquiv_greenCuspidal] using
    TauCeti.HallAlgebra.greenCuspidal_ofEnd_eq_mul (g := g) (a := a) fun z h1 h2 ↦
      (h_scale z (by simpa [Nat.card_eq_fintype_card] using h1)
        (by simpa [Nat.card_eq_fintype_card] using h2)).symm

end CuspidalSupport

/-!
## Values of μ and C_η at multiplication by a field generator

Let z generate a finite extension F = k[z] of k; class functions are evaluated at multiplication by
z.
-/

section CuspidalAtScalars

open Module Matrix Finset Hall Polynomial Fintype Algebra minpoly Lagrange Submodule StableSubspace
  GeneralLinearGroup

attribute [local instance low] Fintype.ofFinite

variable {k K F V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Field F]
  [Algebra k F]
  (z : PowerBasis k F) [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
  [Module.Finite k V]

section
variable [Finite F]

/-- The order of GL_n(k), for a finite field k with q elements, is the product of q^i (q^{i+1} − 1)
over 0 ≤ i < n, as an identity in any commutative ring. -/
lemma card_GL_eq_prod {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    Nat.card (GL n k) =
      ∏ i ∈ range (Fintype.card n), (Nat.card k ^ i * (Nat.card k ^ (i + 1) - 1) : R) := by
  have h_card : Nat.card (GL n k) = Nat.card (GL (Fin (card n)) k) :=
    Nat.card_congr (Units.mapEquiv (reindexRingEquiv k (equivFin n)).toMulEquiv).toEquiv
  rw [h_card, TauCeti.natCard_GL_fin k]
  push_cast [Nat.cast_sub (Nat.one_le_pow _ _ (Nat.card_pos (α := k)))]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_range_id, Nat.choose_two_right]

/-- Let `F = k[z]` be a finite field extension of the finite field `k`, given by a power basis `z`,
and let `Q` be the number of elements of `F`. Let `V` be an `F`-space of dimension `d`, let
`N = ∏_{0≤i<d} (X − Q^i)`, and let `g` be multiplication by `z` on `V`, viewed as a `k`-linear
endomorphism. Then `moebius` (the inverse μ of the constant function 𝟙 under the induction product
on functions of similarity classes) takes the value `N(0)` at the class of `g`, and
`greenCuspidal k η` (the class function `C_η = (β_η·μ) ∗ 𝟙`) takes the value `−N′(1)` times the sum
of `η` over the roots in `K` of the minimal polynomial of `z`. -/
lemma moebius_and_greenCuspidal_lsmul (η : K → ℂ) :
    let N : ℂ[X] := nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)
    let g : Module.End k V := lsmul k k V z.gen
    moebius (simClassOf g) = N.eval 0 ∧
    greenCuspidal k η (simClassOf g) =
      -(((minpoly k z.gen).aroots K).map η).sum * N.derivative.eval 1 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa [← Hall.hallEquiv_moebius] using
      TauCeti.HallAlgebra.moebius_ofEnd_lsmul (k := k) (V := V) z.adjoin_gen_eq_top
  · have h :=
      TauCeti.HallAlgebra.greenCuspidal_ofEnd_lsmul (k := k) (V := V) z.adjoin_gen_eq_top η
    rw [neg_mul, mul_comm, ← neg_mul] at h
    simpa [← Hall.hallEquiv_greenCuspidal] using h

/-- Let F = k[z] have Q elements and let V be an F-space of dimension d. At multiplication by z
on V, μ = 𝟙⁻¹ takes the value N(0), where N = ∏_{0≤i<d} (X − Q^i). -/
lemma moebius_simClassOf_lsmul :
    moebius (simClassOf (lsmul k k V z.gen)) =
      (nodal (range (finrank F V)) fun i : ℕ ↦ ((Nat.card F ^ i : ℕ) : ℂ)).eval 0 :=
  (moebius_and_greenCuspidal_lsmul (K := k) z fun _ : k ↦ (0 : ℂ)).1

end

/-- Let k be a finite field, μ (`moebius`) the inverse of the constant class function 𝟙 for the
parabolic-induction product ∗, and C_η = `greenCuspidal k η` = (β_η·μ) ∗ 𝟙 for η : K → ℂ, where β_η
is the eigenvalue sum of η. Let F = k[z] and V a non-zero finite-dimensional F-space. Then the value
of the pointwise product C_η·μ at multiplication by z on V, times #V - 1, is the sum of η over the
roots in K of the minimal polynomial of z, times the order of the centraliser of z in GL_k(V). -/
lemma mulMoebius_greenCuspidal_lsmul (η : K → ℂ) [Nontrivial V] :
    (greenCuspidal k η).mulMoebius (simClassOf (lsmul k k V z.gen)) * (Nat.card V - 1 : ℕ) =
      (((minpoly k z.gen).aroots K).map η).sum *
        Nat.card {e : V ≃ₗ[k] V // ∀ x : V, e (z.gen • x) = z.gen • e x} := by
  let := Fintype.ofFinite k
  simpa [mulMoebius, ← Hall.hallEquiv_greenCuspidal, ← Hall.hallEquiv_moebius] using
    TauCeti.HallAlgebra.greenCuspidal_mul_moebius_ofEnd_lsmul (k := k) (V := V) (z := z.gen) η

end CuspidalAtScalars

/-!
## The inner product of C_η with B·μ

Let L be a finite extension of the finite field k, and let φ be a k-embedding of L into a field K.
Let η be a function K → ℂ.
-/

section CuspidalInnerProduct

open Polynomial Finset Hall Module LinearMap minpoly IntermediateField
  GeneralLinearGroup IsGalois LinearEquiv FiniteField ComplexConjugate Fintype IsTorsionBySet

attribute [local instance low] Fintype.ofFinite

variable {k : Type*} [Field k] {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

variable [Finite k]

/-- Let k be a finite field, K a field over k, η : K → ℂ, and C_η = `greenCuspidal k η` = (β_η·μ)
∗ 𝟙. Here β_η is the eigenvalue sum of η, μ (`moebius`) is the inverse of the constant class
function 𝟙 for the parabolic-induction product ∗, and B·μ is the pointwise product. For a finite
extension L of k with a k-embedding φ : L → K and any class function B, the average over
GL_{[L:k]}(k) of conj C_η times B·μ (`rankInner`) is the mean (`finMean`) over z ∈ L^× of conj η(φz)
times B at the class of multiplication by z on L. -/
lemma rankInner_greenCuspidal_mulMoebius {L : Type*} [Field L] [Finite L] [Algebra k L]
    (φ : L →ₐ[k] K) (B : Hall k) :
    rankInner (finrank k L) (greenCuspidal k η) B.mulMoebius =
      finMean fun z : Lˣ ↦ conj (η (φ z)) * B (simClassOf (mulLeft k z.val)) := by
  -- Translate both sides through `hallEquiv` to apply Tau Ceti's torus inner product formula.
  let := Classical.decEq k; let := Fintype.ofFinite k
  have h := TauCeti.HallAlgebra.rankInner_greenCuspidal_fun_mul_moebius η φ (hallEquiv B)
  have h_lhs : rankInner (finrank k L) (greenCuspidal k η) B.mulMoebius =
      TauCeti.HallAlgebra.rankInner (finrank k L) (TauCeti.HallAlgebra.greenCuspidal K η)
        (fun c ↦ hallEquiv B c * TauCeti.HallAlgebra.moebius c) := by
    rw [rankInner, TauCeti.HallAlgebra.rankInner_def,
      finMean_equiv Matrix.GeneralLinearGroup.toLin.toEquiv (fun _ ↦ rfl), finMean_eq,
      Fintype.expect_eq_sum_div_card]
    refine congrArg (· / _) <| Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← Hall.hallEquiv_greenCuspidal, ← Hall.hallEquiv_moebius]
    simp only [hallEquiv_apply, simClassEquiv_symm_ofEnd, mulMoebius]
    rfl
  rw [h_lhs, h, finMean_eq, Fintype.expect_eq_sum_div_card]
  refine congrArg₂ (· / ·)
    (Finset.sum_congr (congrArg (@Finset.univ Lˣ) (Subsingleton.elim _ _)) fun z _ ↦ ?_)
    (congrArg Nat.cast (Fintype.card_congr (.refl _)))
  rw [hallEquiv_apply, simClassEquiv_symm_ofEnd,
    show Algebra.lmul k L z.val = mulLeft k z.val from LinearMap.ext fun _ ↦ rfl]

/-- The characteristic of a finite field is prime. -/
instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

end CuspidalInnerProduct

end New
