module

public import Nematic.Iterates

/-!
# Local commutator kernels on the infinite lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

def evalComm (ω : State) (z : Cell) (i : Ind) (w : Word Cell) :=
  ω ([(z,i)] ++ w) - ω (w ++ [(z,i)])

variable {J : ℝ} {ω : State} {A B : Mat} {k : ℕ}

theorem evalComm_bound (h : Local ω) (z : Cell) (i : Ind) (w : Word Cell) :
    ‖evalComm ω z i w‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (h.bound _) (h.bound _)).trans (by norm_num)

theorem evalComm_ti (h : TI ω) (x y : Cell) (i : Ind) (w : Word Cell) :
    ∀ᶠ D in (atTop : Filter Domain),
    moment (rho D ω) (delta (site D x i) (lab D (relabel (y+·) w))) =
      evalComm ω (x-y) i w := by
  filter_upwards [lab_ti h y ([(x-y,i)] ++ w),lab_ti h y (w ++ [(x-y,i)])] with D h1 h2
  simp only [relabel_append,relabel_cons,relabel_nil,add_sub_cancel,lab_append,one_lab] at h1 h2
  rw [delta_apply,moment_sub,h1,h2]; rfl

def coef (v : Expansion J A k) (B : Mat) (z : Cell) (ω : State) :=
  (∑ i : Ind, (B i.1 i.2) * ∑ j, v.c j * evalComm ω z i (v.w j)).re

theorem coef_bound (h : Local ω) (v : Expansion J A k) (B : Mat) (z : Cell) :
    |coef v B z ω| ≤ 2 * scale B * rate A k := by
  unfold coef
  apply (Complex.abs_re_le_norm _).trans
  rw [show 2*scale B*rate A k = ∑ i : Ind, ‖B i.1 i.2‖ * (rate A k*2) by
    rw [← Finset.sum_mul,scale]; ring]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right v.bound (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (evalComm_bound h _ _ _) (norm_nonneg _)

theorem coef_continuous (v : Expansion J A k) (B : Mat) (z : Cell) :
    Continuous (coef v B z) := by
  unfold coef evalComm
  fun_prop

theorem coef_mix (v : Expansion J A k) (B : Mat) (z : Cell) (ω η : State) (a b : ℝ) :
    coef v B z (a • ω + b • η) = a * coef v B z ω + b * coef v B z η := by
  have hre (x : ℝ) (c : ℂ) : x*c.re = ((x:ℂ)*c).re := by simp
  simp only [coef,evalComm,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    hre,← Complex.add_re,Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg Complex.re
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_congr rfl fun j _ => by ring

theorem delta_sum {X ι : Type} [Fintype X] (s : Finset ι) (F : ι → Op X) (G : Op X) :
    delta (∑ i ∈ s, F i) G = ∑ i ∈ s, delta (F i) G := by
  simp only [delta_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]

theorem delta_scalar {X : Type} [Fintype X] (z : ℂ) (F G : Op X) :
    delta (z • F) G = z • delta F G := by
  rw [delta_apply,delta_apply,Matrix.smul_mul,Matrix.mul_smul,smul_sub]

theorem coef_eventually (h : TI ω) (v : Expansion J A k) (x y : Cell) (B : Mat) :
    ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (localOp D x B) (iter D J y A k) = coef v B (x-y) ω := by
  have hg : ∀ᶠ D in (atTop : Filter Domain), ∀ (i : Ind) (j : v.I),
      moment (rho D ω) (delta (site D x i) (lab D (relabel (y+·) (v.w j)))) =
        evalComm ω (x-y) i (v.w j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => evalComm_ti h x y i _
  filter_upwards [v.eval y,hg] with D hd he
  simp only [number,hd,localOp,delta_sum,delta_scalar,map_sum,map_smul,
    moment_sum,moment_smul,he,coef,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- Infinite-volume moments, defined without reference to eigenvectors, gaps or a dynamics. -/
def comm (J : ℝ) (B A : Mat) (k : ℕ) (z : Cell) (ω : State) :=
  limUnder (atTop : Filter Domain) fun D =>
    number (rho D ω) (localOp D z B) (iter D J 0 A k)

theorem comm_eq (h : TI ω) (v : Expansion J A k) (z : Cell) (B : Mat) :
    comm J B A k z ω = coef v B z ω := by
  have hg := coef_eventually h v z 0 B
  rw [sub_zero] at hg
  exact (tendsto_const_nhds.congr' (hg.mono fun _ he => he.symm)).limUnder_eq

variable (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
include ht hu

theorem comm_eventually (h : TI ω) (x y : Cell) (B A : Mat) (k : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (localOp D x B) (iter D J y A k) = comm J B A k (x-y) ω := by
  rw [comm_eq h (expand A ht hu k)]
  exact coef_eventually h _ _ _ _

theorem comm_bound (h : TI ω) (B A : Mat) (k : ℕ) (z : Cell) :
    |comm J B A k z ω| ≤ 2 * scale B * rate A k := by
  rw [comm_eq h (expand A ht hu k)]
  exact coef_bound h.1 _ _ _

theorem comm_zero (h : TI ω) (B A : Mat) {z : Cell} (hz : z ∉ cube k) :
    comm J B A k z ω = 0 := by
  obtain ⟨D,he,hc⟩ := ((comm_eventually ht hu h z 0 B A k).and (iter_comm ht hu A 0 k)).exists
  rw [sub_zero] at he
  rw [← he,number,delta_apply,(hc z (by simpa) B).eq,sub_self]
  simp [moment]

end Nematic.Response
