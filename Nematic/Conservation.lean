module

public import Nematic.CommKernel
public import Nematic.Between

/-!
# On-site rotations and annihilation of the constant Fourier mode
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch

theorem generator_adj (a : C → ℝ) : (generator a)ᴴ = generator a := by
  simp [generator,conjTranspose_sum,spin_hermitian]

variable {X : Type} [Fintype X] {x y : X}

def total (X : Type) [Fintype X] (A : Mat) := ∑ x : X, put x A

omit [Fintype X] in
theorem put_gen (a : C → ℝ) (x : X) :
    put x (generator a) = ∑ i, (a i : ℂ) • put x (spin i) := by
  simp only [put,generator,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem spin_swap (h : x ≠ y) (a : C) :
    Commute (put x (spin a) + put y (spin a)) (swapOp x y) := by
  have ha (z w : X) (hne : z ≠ w) :
      put z (spin a) * swapOp z w = swapOp z w * put w (spin a) := by
    simp only [spin,put_sub,put_single,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,move_swap hne]
  have hb := ha _ _ h.symm
  rw [swap_symm h] at hb
  show _ * _ = _ * _
  rw [Matrix.add_mul,ha _ _ h,hb,Matrix.mul_add,add_comm]

theorem spin_pair (h : x ≠ y) (a : C) :
    Commute (put x (spin a) + put y (spin a)) (pairOp x y) := by
  have he : (put x (spin a) + put y (spin a)) * pairOp x y = 0 := by
    simp only [spin,put_sub,put_single,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,move_pair h]
    abel
  have hh := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_add,put_adj,put_adj,spin_hermitian,pair_adj _ _ h,
    conjTranspose_zero] at hh
  exact he.trans hh.symm

theorem rotation_dot (h : x ≠ y) (a : C → ℝ) :
    Commute (total X (generator a)) (dotSpin x y) := by
  let A := generator a
  have he : total X (generator a) = (∑ z ∈ (Finset.univ.erase x).erase y, put z A)
      + (put x A + put y A) := by
    unfold total A
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),← Finset.sum_erase_add _ _
      (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ y⟩)]
    abel
  rw [he]
  apply Commute.add_left
  · apply Commute.sum_left
    intro z hz
    simp at hz
    exact Commute.sum_right _ _ _ fun _ _ => (put_comm hz.2 _ _).mul_right (put_comm hz.1 _ _)
  rw [dot_eq,put_gen,put_gen,← Finset.sum_add_distrib]
  apply Commute.sum_left
  intro i _
  rw [← smul_add]
  exact ((spin_swap h i).sub_right (spin_pair h i)).smul_left _

theorem conservation {G : Bonds X} (hg : Simple G) (J : ℝ) (a : C → ℝ) :
    Commute (total X (generator a)) (hamiltonian J 1 G) := by
  apply Commute.sum_right
  intro e he
  have h := rotation_dot (hg _ he).1 a
  exact (h.smul_right _).sub_right ((h.pow_right _).smul_right _)

theorem total_local (D : Domain) (A : Mat) (x : Cell) :
    Commute (total (Space D) A) (localOp D x A) := by
  by_cases h : x ∈ region D
  · rw [localOp_eq (D := D) ⟨x,h⟩]
    apply Commute.sum_left
    intro y _
    by_cases hh : y = (⟨x,h⟩ : Space D)
    · rw [hh]; exact Commute.refl _
    exact put_comm hh _ _
  simp [localOp,site,h]

theorem total_iter (D : Domain) (J : ℝ) (a : C → ℝ) (y : Cell) (k : ℕ) :
    Commute (total (Space D) (generator a)) (iter D J y (generator a) k) := by
  induction k with
  | zero => simpa only [iter,pow_zero,one_apply_eq_self] using total_local D (generator a) y
  | succ k ih =>
    have h := conservation (neighborhood D).simple J a
    rw [iter_succ,delta_apply]
    exact (h.mul_right ih).sub_right (ih.mul_right h)

theorem number_sum {ι : Type} (m : Table X) (s : Finset ι) (F : ι → Op X) (G : Op X) :
    number m (∑ i ∈ s, F i) G = ∑ i ∈ s, number m (F i) G := by
  simp only [number,delta_sum,moment_sum,Complex.re_sum]

theorem number_zero {F G : Op X} (m : Table X) (h : Commute F G) : number m F G = 0 := by
  simp [number,delta_apply,h.eq,moment]

theorem comm_sum {J : ℝ} {ω : State} (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (h : TI ω)
    (a : C → ℝ) (k : ℕ) :
    ∑ z ∈ cube k, comm J (generator a) (generator a) k z ω = 0 := by
  let A := generator a
  have hg : ∀ᶠ D in (atTop : Filter Domain), ∀ z ∈ cube k,
      number (rho D ω) (localOp D z A) (iter D J 0 A k) = comm J A A k z ω :=
    (eventually_all_finset _).mpr fun z _ => by simpa using comm_eventually ht hu h z 0 A A k
  obtain ⟨D,he,hc,hd⟩ := (hg.and ((iter_comm ht hu A 0 k).and (eventually_ge_atTop (cube k)))).exists
  let f (x : Cell) := number (rho D ω) (localOp D x A) (iter D J 0 A k)
  have hs : cube k ⊆ region D := Finset.Subset.trans hd (sub D)
  calc
    _ = ∑ z ∈ cube k, f z := (Finset.sum_congr rfl he).symm
    _ = ∑ z ∈ region D, f z := Finset.sum_subset hs (fun z _ hz =>
      number_zero _ (hc z (by simpa) A))
    _ = ∑ z : Space D, f z.val := (Finset.sum_attach _ f).symm
    _ = 0 := by
      simp only [f,localOp_eq,← number_sum]
      exact number_zero _ (total_iter D J a 0 k)

end Nematic.Response
