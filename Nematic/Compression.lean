module

public import Nematic.Stationary

/-!
# Finite sections of the ground-state excitation form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

/-- The range of u carries the compression of d. Symmetry on test vectors
makes all matrix elements independent of the choice of representatives. -/
theorem diagonalize {V W : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (u d : V →ₗ[ℂ] W) (hs : ∀ x y, ⟪u x, d y⟫_ℂ = ⟪d x, u y⟫_ℂ)
    (hp : ∀ x, 0 ≤ (⟪u x, d x⟫_ℂ).re) :
    ∃ (n : ℕ) (E : Fin n → ℝ) (a : W → Fin n → ℂ),
      (∀ i, 0 ≤ E i) ∧ (∀ f, ∃ x, a (u x) = f) ∧
      (∀ x v, ⟪u x, v⟫_ℂ = ∑ i, conj (a (u x) i) * a v i) ∧
      ∀ x i, a (d x) i = (E i : ℂ) * a (u x) i := by
  let K := u.range
  let v : V →ₗ[ℂ] K := u.rangeRestrict
  let q : W →L[ℂ] K := K.orthogonalProjectionOnto
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective v u.range_rangeRestrict
  have hr' (z : K) : u (r z) = (z : W) :=
    congrArg Subtype.val (LinearMap.congr_fun hr z)
  let T : K →ₗ[ℂ] K := q.toLinearMap.comp (d.comp r)
  have hform (z w : K) : ⟪z, T w⟫_ℂ = ⟪u (r z), d (r w)⟫_ℂ := by
    rw [hr']
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left z _
  have ht : T.IsSymmetric := by
    intro z w
    rw [← inner_conj_symm,hform,hform,inner_conj_symm,hs]
  have ht' (x : V) : T (v x) = q (d x) := by
    apply ext_inner_left ℂ
    intro z
    rw [hform,hs,hr',Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
      ← hr' z,hs]
    rfl
  let n := Module.finrank ℂ K
  let b := ht.eigenvectorBasis (n:=n) rfl
  let E := ht.eigenvalues (n:=n) rfl
  have hs' (i) : T (b i) = (E i : ℂ) • b i := ht.apply_eigenvectorBasis rfl i
  let a := fun w : W => fun i => ⟪b i, q w⟫_ℂ
  have hv (x) : q (u x) = v x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (v x)
  refine ⟨n,E,a,?_,?_,?_,?_⟩
  · intro i
    have h := hp (r (b i))
    rw [← hform,hs',inner_smul_right,inner_self_eq_norm_sq_to_K,b.norm_eq_one] at h
    simpa using h
  · intro f
    let z := b.repr.symm (WithLp.toLp 2 f)
    refine ⟨r z,?_⟩
    funext i
    rw [hr']
    change ⟪b i, K.orthogonalProjectionOnto (z:W)⟫_ℂ = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,← b.repr_apply_apply]
    simp [z]
  · intro x w
    simp only [a,hv,inner_conj_symm,b.sum_inner_mul_inner]
    exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (v x) w).symm
  · intro x i
    simp only [a,hv,← ht',← ht _ _,hs',inner_smul_left,Complex.conj_ofReal]

variable {X : Type} [Fintype X] {m : Table X} {H : Op X}

abbrev Purification (X : Type) [Fintype X] := EuclideanSpace ℂ (Config X × Config X)

def ket (ψ : Config X → Wave X) : Op X →ₗ[ℂ] Purification X where
  toFun A := WithLp.toLp 2 (fun ij => (A *ᵥ ψ ij.1) ij.2)
  map_add' A B := by
    apply PiLp.ext
    intro i
    simp [add_mulVec]
  map_smul' c A := by
    apply PiLp.ext
    intro i
    simp [smul_mulVec]

theorem ket_inner (ψ : Config X → Wave X) (A B : Op X) :
    ⟪ket ψ A, ket ψ B⟫_ℂ = moment (family ψ) (Aᴴ * B) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fintype.sum_prod_type,moment_family]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev,← mulVec_mulVec]
  change (∑ j, (B *ᵥ ψ i) j * star ((A *ᵥ ψ i) j)) =
    star (ψ i) ⬝ᵥ (Aᴴ *ᵥ (B *ᵥ ψ i))
  rw [dotProduct_mulVec,vecMul_conjTranspose,star_star,dotProduct_comm]
  rfl

theorem delta_apply (H F : Op X) : delta H F = H*F-F*H := rfl

theorem modes_of_form {S : X → Prop} (hm : Rep m)
    (hs : ∀ F ∈ interior S, ∀ G ∈ interior S, moment m (Fᴴ*delta H G) = moment m ((delta H F)ᴴ*G))
    (hp : ∀ F ∈ interior S, 0 ≤ (moment m (Fᴴ*delta H F)).re) :
    ∃ n E a, Modes m H S n E a := by
  obtain ⟨ψ,rfl⟩ := hm
  let u := (ket ψ).domRestrict (interior S)
  let d := ((ket ψ).comp (delta H)).domRestrict (interior S)
  have hs' (x y : interior S) : ⟪u x, d y⟫_ℂ = ⟪d x, u y⟫_ℂ := by
    simpa only [u,d,LinearMap.domRestrict_apply,LinearMap.comp_apply,ket_inner] using
      hs x x.property y y.property
  have hp' (x : interior S) : 0 ≤ (⟪u x, d x⟫_ℂ).re := by
    simpa only [u,d,LinearMap.domRestrict_apply,LinearMap.comp_apply,ket_inner] using
      hp x x.property
  obtain ⟨n,E,a,he,hf,hi,hd⟩ := diagonalize u d hs' hp'
  refine ⟨n,E,a ∘ ket ψ,he,fun f => ?_,fun F hF G => ?_,fun F hF i => hd ⟨F,hF⟩ i⟩
  · obtain ⟨x,hx⟩ := hf f
    exact ⟨x,x.property,hx⟩
  rw [← ket_inner]
  exact hi ⟨F,hF⟩ _

end Nematic.Response
