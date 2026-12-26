module

public import Nematic.Translate

/-!
# Comparison of the variances of a window and two adjacent copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n : ℕ}

def cov (ω : State) (A : Mat) (x y : Cell) := (two ω x y A A).re
def variance (ω : State) (A : Mat) (F : Domain) :=
  (∑ x ∈ F, ∑ y ∈ F, cov ω A x y) / (F.card:ℝ)^2

theorem cov_shift (h : TI ω) (A : Mat) (x y z : Cell) :
    cov ω A (x+z) (y+z) = cov ω A x y := by
  have he (i j : Ind) : ω [(x+z,i),(y+z,j)] = ω [(x,i),(y,j)] := by
    simpa [add_comm z] using h.2 z [(x,i),(y,j)]
  simp only [cov,two,he]

theorem var_shift (h : TI ω) (A : Mat) (F : Domain) (z : Cell) :
    variance ω A (shift F z) = variance ω A F := by
  simp only [variance,shift_sum,shift_card,cov_shift h]

theorem cov_value (hl : Local ω) (b : BasisOn J ω D) (ha : Probe A)
    {x y : Cell} (hx : x ∈ D) (hy : y ∈ D) :
    cov ω A x y = ∑ i, product b A x y i := by
  have he := dot_value b (interior_local hx A) (localOp D y A)
  rw [local_adj _ _ ha.adj,localOp_eq (D:=D) ⟨x,sub D hx⟩,localOp_eq (D:=D) ⟨y,sub D hy⟩,
    put_pair _ (show Rep (rho D ω) from hl.rep _)] at he
  unfold product channel
  rw [localOp_eq (D:=D) ⟨x,sub D hx⟩,localOp_eq (D:=D) ⟨y,sub D hy⟩]
  exact he

theorem var_value (hl : Local ω) (b : BasisOn J ω D) (ha : Probe A) (hf : F ⊆ D) :
    variance ω A F = mass2 (field b A F)/(F.card:ℝ)^2 := by
  rw [variance,← dot_self,← total_value,← dot_value b (total_mem hf A),total_adj ha]
  congr 1
  have he (x y) (hx : x ∈ F) (hy : y ∈ F) :
      cov ω A x y = (moment (rho D ω) (localOp D x A * localOp D y A)).re := by
    rw [localOp_eq (D:=D) ⟨x,sub D (hf hx)⟩,localOp_eq (D:=D) ⟨y,sub D (hf hy)⟩,
      put_pair _ (show Rep (rho D ω) from hl.rep _)]
    rfl
  conv_rhs => arg 1; arg 2; arg 1; rw [total]
  simp only [Matrix.sum_mul,moment_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [total,Matrix.mul_sum,moment_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun y hy => he _ _ hx hy

theorem parallelogram (v w : Fin n → ℂ) :
    mass2 (v+w) + mass2 (v-w) = 2*mass2 v + 2*mass2 w := by
  simp only [mass2,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem double_variance (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : Probe A) (F : Domain) (hf : F.Nonempty) (a : Bool) (l : ℕ)
    (hd : Disjoint F (shift F (l • step a))) :
    variance ω A F ≤ variance ω A (F ∪ shift F (l • step a)) + 7*l/(2*F.card:ℝ) := by
  let G := shift F (l • step a)
  obtain ⟨D,hD,ht'⟩ := ((eventually_ge_atTop (F ∪ G)).and (translate hm ht hu ha F a l)).exists
  obtain ⟨s⟩ := sections_exist hm ht hu
  have h1 : F ⊆ D := Finset.subset_union_left.trans hD
  have h2 : G ⊆ D := Finset.subset_union_right.trans hD
  have hc : (F.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hf).ne'
  have hg : G.card = F.card := shift_card ..
  have hv : mass2 (field (s D) A G) = mass2 (field (s D) A F) := by
    have he : variance ω A G = variance ω A F := var_shift hm.1 _ _ _
    rw [var_value hm.1.1 (s D) ha h2,var_value hm.1.1 (s D) ha h1,hg] at he
    exact (div_left_inj₀ (pow_ne_zero 2 hc)).mp he
  have he := parallelogram (field (s D) A F) (field (s D) A G)
  rw [hv] at he
  have hh : field (s D) A (F ∪ G) = field (s D) A F + field (s D) A G := Finset.sum_union hd
  change variance ω A F ≤ variance ω A (F ∪ G) + _
  rw [var_value hm.1.1 (s D) ha h1,var_value hm.1.1 (s D) ha hD,hh,
    Finset.card_union_of_disjoint hd,hg,Nat.cast_add]
  have hc' : 0 < (F.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hf
  rw [← two_mul]
  field_simp
  linarith only [he,ht' (s D)]

end Nematic.Velocity
