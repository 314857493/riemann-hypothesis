module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.End.FiniteField
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Semisimple
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Lib.LocalGL.Green.HallAlgebra
import Lib.General.LinearAlgebra.MatrixPolynomials
import Lib.General.NumberTheory.FrobeniusOrbits

/-!
# Cuspidal class functions on GL_n over a finite field: μ, supports, values, inner products

Let `k` be a finite field. `New.Hall k` is the ring of functions on the similarity classes
`New.SimClass k` of endomorphisms over `k`, with the parabolic induction product. In it,
𝟙 = `New.Hall.constOne` is the constant function 1, μ = `New.Hall.moebius` is its inverse, and
C_η = `New.Hall.greenCuspidal k η`. The file proves that C_η is cuspidal and that cuspidal functions
vanish off classes whose characteristic polynomial is a power of an irreducible polynomial. It
computes μ and C_η at multiplication by a field generator, and writes the inner product of C_η with
B·μ as a mean over the units of a field extension.

## Main definitions and results

* `New.Hall.isSemisimple_of_moebius_ne_zero`: μ is a Möbius
  function on the lattice of stable subspaces, so it vanishes off semisimple classes.
* `New.Hall.greenCuspidal_mul_constOne`, `New.Hall.isCuspidal_greenCuspidal`: C_η ∗ 𝟙 = −β_η, and
  C_η is cuspidal.
* `New.Hall.IsCuspidal.exists_charpoly_eq_pow`: a cuspidal function vanishes at the class of `g`
  unless the characteristic polynomial of `g` is a power of an irreducible one.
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

/-- An endomorphism at whose class `μ` does not vanish is semisimple. -/
lemma isSemisimple_of_moebius_ne_zero (h_mu_ne : moebius (simClassOf g) ≠ 0) : g.IsSemisimple := by
  classical
  let : Fintype g.invtSubmodule := fintypeStableSubspace
  let : LocallyFiniteOrder g.invtSubmodule := Fintype.toLocallyFiniteOrder
  have h_inv := IncidenceAlgebra.moebius_inversion_bot (𝕜 := ℂ)
    (fun U : g.invtSubmodule ↦ moebius (simClassOf (endOnSub U)))
    (fun U ↦ if U = ⊥ then 1 else 0) (fun X ↦ ?_) ⊤
  · have h_top : simClassOf (endOnSub (⊤ : g.invtSubmodule)) = simClassOf g :=
      simClassOf_eq_of_equiv topEquiv fun _ ↦ rfl
    rw [h_top] at h_inv
    refine g.isSemisimple_of_moebius_ne_zero ?_
    rw [g.moebius_ofEnd_eq_mu]
    simpa [h_inv] using h_mu_ne
  · have h_sub : ∀ v : (X : Submodule k V),
        (X : Submodule k V).subtype (endOnSub X v) = g ((X : Submodule k V).subtype v) := by aesop
    have h_reindex (F : StableSubspace (endOnSub X) → ℂ) :
        ∑ W, F W = ∑ U : StableSubspace g, if (U : Submodule k V) ≤ X then
          F (comap (X : Submodule k V).subtype h_sub U) else 0 := by
      simpa [sum_filter] using sum_comap (g := endOnSub X) (X : Submodule k V).subtype h_sub F
    rw [← Finset.filter_ge_eq_Iic]
    change (if X = ⊥ then 1 else 0) =
      ∑ U ∈ univ.filter fun U : StableSubspace g ↦ U.val ≤ X.val, moebius (simClassOf U.endOnSub)
    by_cases hX : X = ⊥ <;>
      simpa +contextual [hX, h_reindex, sum_filter] using
        (sum_moebius_simClassOf_endOnSub (g := endOnSub X)).symm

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
    have h_mackey : (moebius * constOne).blockAverage (simClassOf x) (simClassOf y) =
        ∑ A : StableSubspace x, (moebius.blockAverage (simClassOf A.endOnSub) *
          constOne.blockAverage (simClassOf A.endOnQuot)) (simClassOf y) :=
      blockAverage_mul moebius constOne x y
    simp_all [F, F', blockAverage_simClassOf, ite_and, ← mul_sum, mul_simClassOf,
      finsum_eq_sum_of_fintype, sum_moebius_simClassOf_endOnSub]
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
    simp_all [injective_iff_map_eq_zero, Prod.ext_iff, mem_prod, DFunLike.ext_iff,
      projection_apply_of_mem_left]
  · -- and it conjugates the block triangular map to `b ⊕ a`; `↓`: membership in `⊥.prod ⊤` has
    -- to be split before the other lemmas act
    simp_all [Prod.ext_iff, ↓mem_prod, DFunLike.ext_iff, projection_apply_of_mem_left]

private lemma hallEquiv_moebius :
    hallEquiv (moebius : Hall k) = TauCeti.HallAlgebra.moebius :=
  TauCeti.HallAlgebra.isUnit_constOne.mul_right_cancel <| by
    rw [TauCeti.HallAlgebra.moebius_mul_constOne, ← hallEquiv_constOne, ← hallEquiv_mul,
      moebius_mul_constOne, hallEquiv_one]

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

private lemma isCuspidal_iff_tauCeti [Fintype k] {F : Hall k} :
    F.IsCuspidal ↔ (hallEquiv F).IsCuspidal := by
  have hba (a : SimClass k) : hallEquiv (F.blockAverage a) =
      TauCeti.HallAlgebra.blockAverage (hallEquiv F) (simClassEquiv a) :=
    TauCeti.HallAlgebra.ext_ofEnd fun _ _ ↦ by
      rw [hallEquiv_apply, simClassEquiv_symm_ofEnd, ← simClassOf_out a, simClassEquiv_simClassOf,
        blockAverage_simClassOf, TauCeti.HallAlgebra.blockAverage_ofEnd, finMean_eq,
        Fintype.expect_eq_sum_div_card]
      exact congrArg (· / _) <| Finset.sum_congr rfl fun _ _ ↦ by
        rw [hallEquiv_apply, simClassEquiv_symm_ofEnd]
        exact congrArg F <| simClassOf_eq_of_equiv (.prodComm k _ _) fun _ ↦ by
          simp [blockTriangularEnd, Module.End.blockTriangular_apply, add_comm]
  rw [IsCuspidal, TauCeti.HallAlgebra.isCuspidal_iff]
  exact ⟨fun h a b ha hb ↦ by
    rw [← simClassEquiv.apply_symm_apply a, ← hba]
    exact h _ _ (by simpa [← dim_simClassEquiv] using ha) (by simpa [← dim_simClassEquiv] using hb),
  fun h a b ha hb ↦ by
    simpa [← hba] using
      h (simClassEquiv a) (simClassEquiv b) (by simpa using ha) (by simpa using hb)⟩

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

/-- If `P(g)` is nilpotent, with `P` monic irreducible, the characteristic polynomial of `g` is a
power of `P`. -/
lemma charpoly_eq_pow_of_isNilpotent {P : k[X]} (hP_irred : Irreducible P) (hP_monic : Monic P)
    (h_nilp : IsNilpotent (aeval g P)) :
    charpoly g = P ^ (finrank k V / P.natDegree) := by
  obtain ⟨j, h_eq⟩ := g.exists_charpoly_eq_pow_of_isNilpotent_aeval hP_irred hP_monic h_nilp
  have h_deg : finrank k V = j * P.natDegree := by
    rw [← charpoly_natDegree g, h_eq, natDegree_pow]
  rw [h_eq, h_deg, Nat.mul_div_cancel _ hP_irred.natDegree_pos]

variable [Finite k]

/-- Let `F` be a cuspidal element of `Hall k`, the complex-valued functions on similarity classes of
endomorphisms of finite-dimensional `k`-spaces. Cuspidal means that the average of `F` over block
triangular endomorphisms with diagonal blocks `a`, `b` vanishes whenever both blocks have nonzero
dimension. If `F` does not vanish at the similarity class of `g`, then the characteristic polynomial
of `g` is `P ^ j` for some irreducible `P ∈ k[X]` and some `j`. -/
lemma Hall.IsCuspidal.exists_charpoly_eq_pow {F : Hall k} (h_cusp : IsCuspidal F)
    (hF_ne : F (simClassOf g) ≠ 0) :
    ∃ (P : k[X]) (j : ℕ), Irreducible P ∧ charpoly g = P ^ j := by
  let := Fintype.ofFinite k
  exact (Hall.isCuspidal_iff_tauCeti.1 h_cusp).exists_charpoly_eq_pow (by simpa using hF_ne)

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

open Classical in
/-- Let `g` be an endomorphism of a finite space `V` and `U ≠ V` a `g`-stable subspace. The sum of
μ at the classes of `g` on `V/W`, over the `g`-stable subspaces `W ⊇ U`, is `0`. -/
private lemma sum_moebius_endOnQuot_eq_zero_of_ne_top {g : Module.End k V}
    (U : StableSubspace g) (hU : (U : Submodule k V) ≠ ⊤) :
    ∑ W : StableSubspace g with (U : Submodule k V) ≤ W.val,
      moebius (simClassOf W.endOnQuot) = 0 := by
  -- The stable subspaces above `U` are those of `V/U`, so this sum is
  -- `(constOne * moebius)(V/U) = 0`.
  have h_mkQ_comm (x : V) :
      (U : Submodule k V).mkQ (g x) = U.endOnQuot ((U : Submodule k V).mkQ x) := rfl
  have h_quo : ∑ W : StableSubspace g with (U : Submodule k V).mkQ.ker ≤ W.val,
      moebius (simClassOf W.endOnQuot) =
        (constOne * moebius : Hall k) (simClassOf U.endOnQuot) := by
    refine (sum_comap (U : Submodule k V).mkQ (g' := U.endOnQuot) h_mkQ_comm _).trans ?_
    simp [mul_simClassOf, finsum_eq_sum_of_fintype]
  rw [mul_comm constOne, moebius_mul_constOne] at h_quo
  simpa [hU, finrank_zero_iff] using h_quo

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
  classical
  -- With `m = finrank F V`, `Q = |F|`: the polynomial `M = ∑_W μ(V/W) X ^ dim W` is monic of degree
  -- `m` and vanishes at `Q ^ j`, `j < m`, so `M = N`; both values are read off from `M`.
  intro N g
  have h_finite_V : Finite V := finite_of_finite k
  -- As `z.gen` generates `F`, a `g`-stable `k`-subspace is an `F`-subspace.
  let S (W : StableSubspace g) : Submodule F V :=
    { toAddSubmonoid := (W : Submodule k V).toAddSubmonoid
      smul_mem' := fun c x hx ↦ by
        obtain ⟨p, rfl⟩ : ∃ p : k[X], c = aeval z.gen p := z.exists_eq_aeval' c
        exact aeval_apply_smul_mem_of_le_comap' hx _ _ W.property }
  let M : ℂ[X] := ∑ W, monomial (finrank F (S W)) (moebius (simClassOf W.endOnQuot))
  -- `M` and `N` agree in degrees `≥ m`: there only `W = ⊤` contributes to `M`, giving `X ^ m`.
  have h_coeff (n : ℕ) (hn : finrank F V ≤ n) : (N - M).coeff n = 0 := by
    let W_top : StableSubspace g := ⟨⊤, fun _ _ ↦ Submodule.mem_top⟩
    have hS_top : S W_top = ⊤ := Submodule.ext fun _ ↦ by simp [S, W_top]
    have hN_monic : N.IsMonicOfDegree (finrank F V) := ⟨by simp [N], nodal_monic⟩
    rw [coeff_sub, ← (isMonicOfDegree_monomial_one _).coeff_eq hN_monic hn, finsetSum_coeff,
      Fintype.sum_eq_single W_top, hS_top, finrank_top]
    · simp [coeff_monomial, finrank_zero_iff, W_top]
    · exact fun W hW ↦ coeff_monomial_of_ne _
        (((S W).finrank_lt fun h ↦ hW (Subtype.ext (top_unique h.ge))).trans_le hn).ne'
  -- `|W| ^ j` counts the `j`-tuples `v` in `W`; for `j < m` no `v` spans `V`.
  have h_root (j : ℕ) (hj : j < finrank F V) : M.eval ((Nat.card F ^ j : ℕ) : ℂ) = 0 := by
    have h_count (W : StableSubspace g) : ((Nat.card F ^ j : ℕ) : ℂ) ^ finrank F (S W) =
        ∑ v : Fin j → V, if span F (.range v) ≤ S W then 1 else 0 := by
      rw [← Nat.cast_pow, pow_right_comm, ← natCard_eq_pow_finrank]
      simp_rw [Nat.card_eq_fintype_card, Nat.cast_pow, Fintype.card_subtype, ← sum_boole,
        Fintype.sum_pow, Fintype.prod_boole, span_le, Set.range_subset_iff, SetLike.mem_coe]
      congr!
    simp_rw [M, eval_finsetSum, eval_monomial, h_count, mul_sum]
    rw [sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    -- The span `U` of `v` is a stable subspace other than `V`, as `j < m`.
    let U : StableSubspace g := ⟨(span F (.range v)).restrictScalars k, by aesop⟩
    have hU_ne : (U : Submodule k V) ≠ ⊤ := by simp [U, mt finrank_le_of_span_eq_top, hj]
    have h_le_iff (W) : span F (.range v) ≤ S W ↔ (U : Submodule k V) ≤ W := Iff.rfl
    simpa [sum_filter, h_le_iff] using sum_moebius_endOnQuot_eq_zero_of_ne_top U hU_ne
  -- `N - M` has degree `< m` and vanishes at the `m` distinct points `Q ^ j`.
  have hN : N = M := eq_of_degree_sub_lt_of_eval_index_eq _
    (Nat.cast_injective.comp (Nat.pow_right_injective Finite.one_lt_card)).injOn
    (by simpa [Finset.card_range, degree_lt_iff_coeff_zero] using h_coeff)
    fun j hj ↦ (eval_nodal_at_node hj).trans (h_root j (mem_range.mp hj)).symm
  rw [hN]
  constructor
  · -- In `moebius = 1 * moebius` and in `M(0)` only `W = ⊥` contributes.
    have hS_subsingleton (W) : Subsingleton (S W) ↔ Subsingleton (W : Submodule k V) := Iff.rfl
    rw [← one_mul moebius]
    simp [M, zero_pow_eq, finrank_zero_iff, mul_simClassOf, finsum_eq_sum_of_fintype,
      eval_finsetSum, hS_subsingleton]
  · -- On `W` the characteristic polynomial is the `dim W`-th power of the minimal polynomial.
    have h_brauer (W : StableSubspace g) : brauerLift k η (simClassOf W.endOnSub) =
        finrank F (S W) * (((minpoly k z.gen).aroots K).map η).sum := by
      change brauerLift k η (simClassOf (lsmul k k (S W) z.gen)) = _
      simp [z.finrank, ← finrank_mul_finrank k F, z.dim_pos.ne', monic z.isIntegral_gen,
        charpoly_eq_pow_of_isNilpotent (irreducible z.isIntegral_gen), Multiset.map_nsmul,
        Multiset.sum_nsmul]
    -- `moebius` is inverse to `constOne`; expand the product over `W` and compare with `M'(1)`.
    have h_cusp : greenCuspidal k η = -brauerLift k η * moebius := by
      grind [moebius_mul_constOne, greenCuspidal_mul_constOne η]
    -- `h_brauer` is applied before `simp` unfolds `brauerLift` (hence `↓`).
    simp [M, h_cusp, ↓h_brauer, derivative_monomial, mul_sum, mul_simClassOf,
      finsum_eq_sum_of_fintype, eval_finsetSum]
    -- The two sums agree term by term up to the order of the factors.
    ac_rfl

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

/-- Let `L` be a finite field that is a `k`-algebra, and `g` a semisimple `k`-linear endomorphism of
`L` whose characteristic polynomial is a power `P ^ j` of an irreducible `P`. Then `g` is conjugate
to a multiplication: there are a `k`-linear automorphism `e` of `L` and `y ∈ L` with
`e ∘ (y * ·) ∘ e⁻¹ = g`. Both `g` and a root of `P` in `L` make `L` a vector space over `k[X]/(P)`,
of the same dimension. -/
lemma exists_conj_mulLeft_eq {L : Type*} [Field L] [Finite L] [Algebra k L] {g : End k L} {P : k[X]}
    {j : ℕ} (hg : g.IsSemisimple) (hP : Irreducible P) (h_charpoly : g.charpoly = P ^ j) :
    ∃ (e : L ≃ₗ[k] L) (y : L), e.conjAlgEquiv k (Algebra.lmul k L y) = g :=
  hg.exists_conj_lmul_eq rfl hP h_charpoly

/-- Let `k` be a field and `L` a finite field over `k`. Conjugating multiplication by `z : L` by a
`k`-linear automorphism `e` of `L` preserves its similarity class. -/
private lemma simClassOf_conjAlgEquiv_lmul {L : Type*} [Field L] [Finite L] [Algebra k L]
    (e : L ≃ₗ[k] L) (z : L) :
    simClassOf (((e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k L)) z) =
      simClassOf (mulLeft k z) :=
  simClassOf_eq_of_equiv e.symm fun x ↦ by simp

variable [Finite k]

/-- Let `k` be a finite field, `K` a field over `k`, `η : K → ℂ`, and `L` a finite extension of `k`
with a `k`-embedding `φ : L →ₐ[k] K`. For any `g : End k L`, the pointwise product
`(greenCuspidal k η).mulMoebius` at the similarity class of `g` equals the sum over `z ∈ L` of
`η (φ z)` times the number of `k`-linear automorphisms `e` of `L` conjugating multiplication by `z`
to `g`, divided by `|Lˣ|`. -/
private lemma mulMoebius_greenCuspidal_simClassOf {L : Type*} [Field L] [Fintype L] [Algebra k L]
    (φ : L →ₐ[k] K) (g : End k L) :
    (greenCuspidal k η).mulMoebius (simClassOf g) =
      (∑ z : L, η (φ z) *
        Nat.card {e : L ≃ₗ[k] L //
          ((e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k L)) z = g}) /
        Nat.card Lˣ := by
  classical
  let ρ (e : L ≃ₗ[k] L) : L →ₐ[k] End k L := (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k L)
  change (greenCuspidal k η).mulMoebius (simClassOf g) =
    (∑ z : L, η (φ z) * Nat.card {e : L ≃ₗ[k] L // ρ e z = g}) / Nat.card Lˣ
  let algebra_LK : Algebra L K := φ.toAlgebra
  rcases em' (∃ (a : L ≃ₗ[k] L) (y : L), ρ a y = g) with h_not_conj | ⟨a, y, rfl⟩
  · -- Off the conjugates of multiplications both sides vanish.
    suffices vanish : (greenCuspidal k η).mulMoebius (simClassOf g) = 0 by simp_all
    by_contra h_ne
    obtain ⟨hC, hμ⟩ : greenCuspidal k η (simClassOf g) ≠ 0 ∧ moebius (simClassOf g) ≠ 0 :=
      mul_ne_zero_iff.mp h_ne
    obtain ⟨P, j, hP, h_charpoly⟩ : ∃ (P : k[X]) (j : ℕ), Irreducible P ∧ charpoly g = P ^ j :=
      (isCuspidal_greenCuspidal η).exists_charpoly_eq_pow hC
    exact h_not_conj (exists_conj_mulLeft_eq (isSemisimple_of_moebius_ne_zero hμ) hP h_charpoly)
  -- At `ρ a y`, `mulMoebius_greenCuspidal_lsmul` for the field `k(y)` gives `#Lˣ` times the value
  -- as the sum of `η` over the roots of `minpoly k y` (simple, and in `L`) times the order of the
  -- centraliser of `y`; compare with the right side term by term.
  have h_card_ne : (Nat.card Lˣ : ℂ) ≠ 0 := by simp
  -- Multiplication by `y` on `L` is the action of the generator of the field `k⟮y⟯`.
  have h_mulLeft : mulLeft k y = Algebra.lsmul k k L (adjoin.powerBasis (integral k y)).gen := rfl
  have h_gen : (adjoin.powerBasis (integral k y)).gen = AdjoinSimple.gen k y := rfl
  rw [eq_div_iff h_card_ne, simClassOf_conjAlgEquiv_lmul, Nat.card_units, h_mulLeft,
    mulMoebius_greenCuspidal_lsmul (adjoin.powerBasis (integral k y)), h_gen, minpoly_gen,
    ← (splits _ y).map_aroots_algebraMap, Multiset.map_map,
    ← sum_mk _ (nodup_roots (.map (separable k y))), sum_mul]
  refine sum_subset_zero_on_sdiff le_top (fun z hz ↦ ?_) fun z hz ↦ ?_
  · -- If `z` is not a root of `minpoly k y`, no `ρ e z` is `ρ a y`.
    have h_aeval_ne (e : L ≃ₗ[k] L) :
        aeval (ρ e z) (minpoly k y) ≠ aeval (ρ a y) (minpoly k y) := by
      simp_all [aeval_algHom_apply, ne_zero_of_finite]
    have h_ne (e : L ≃ₗ[k] L) : ρ e z ≠ ρ a y :=
      ne_of_apply_ne (fun f ↦ aeval f (minpoly k y)) (h_aeval_ne e)
    simp [h_ne]
  · -- If `y = c z`, then `e ↦ a * e * c` maps the centraliser of `y` onto the `e` with
    -- `ρ e z = ρ a y`.
    obtain ⟨-, h_root⟩ : minpoly k y ≠ 0 ∧ aeval z (minpoly k y) = 0 := mem_aroots.mp hz
    obtain ⟨c, rfl⟩ : ∃ c : Gal(L/k), c z = y :=
      exists_algEquiv_of_root (IsAlgebraic.of_finite k _) h_root
    rw [Nat.card_congr ((Equiv.mulLeft a * .mulRight c).subtypeEquiv fun e ↦ ?_)]
    · rfl
    · rw [LinearMap.ext_iff]
      have h_comm_iff (v : L) :
          e (AdjoinSimple.gen k (c z) • v) = AdjoinSimple.gen k (c z) • e v ↔
            ρ ((Equiv.mulLeft a * Equiv.mulRight (c : L ≃ₗ[k] L)) e) z ((a * e) v) =
              ρ a (c z) ((a * e) v) := by
        simp [ρ, Algebra.smul_def, mul_eq_trans]
      exact (a * e).forall_congr h_comm_iff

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
  classical
  -- `ρ e z` is the conjugate by `e` of multiplication by `z`. The function
  -- `(greenCuspidal k η).mulMoebius` is induced from `η ∘ φ` (`induced`); the claim is then
  -- Frobenius reciprocity, `μ` being real.
  let ρ (e : L ≃ₗ[k] L) : L →ₐ[k] End k L := (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k L)
  have : Finite (L ≃ₗ[k] L) := DFunLike.finite (L ≃ₗ[k] L)
  have cls_conj (e : L ≃ₗ[k] L) (z : L) : simClassOf (ρ e z) = simClassOf (mulLeft k z) :=
    simClassOf_conjAlgEquiv_lmul e z
  have induced (g : End k L) : (greenCuspidal k η).mulMoebius (simClassOf g) =
      (∑ z, η (φ z) * Nat.card {e // ρ e z = g}) / Nat.card Lˣ :=
    mulMoebius_greenCuspidal_simClassOf η φ g
  have unit_eq (e : L ≃ₗ[k] L) (z : Lˣ) (g : (End k L)ˣ) : ρ e z = g.val ↔ z.map (ρ e) = g :=
    .symm Units.ext_iff
  -- Write both sides as sums, drop `z = 0` (it gives no unit `g`) and sum over `g` first.
  refine star_injective ?_
  simp only [rankInner_eq_classInner_simClassOf, classInner, finMean]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp [induced, cls_conj, unit_eq, New.sum_eq_add_sum_units (K := L), mul_left_comm, Ne.symm,
    mul_div, Fintype.card_subtype, ← sum_boole, ← sum_comm_cycle,
    ← sum_div, mul_sum, field, card_congr (generalLinearEquiv k L).toEquiv, mul_comm _ (η _)]

/-- The characteristic of a finite field is prime. -/
instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

end CuspidalInnerProduct

end New
