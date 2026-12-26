module

public import Nematic.RoomForm
public import Nematic.RoomIncident

/-!
# The boundary channels and differential of the amplified square lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {u : ℝ} {n : ℕ}

theorem lattice_bounded (x : Cell) (i : Ind) : Bounded (lattice x i) := by
  refine ⟨1,zero_le_one,Eventually.of_forall fun n Y => ?_⟩
  change hs (twin (entry n x i)*Y) (twin (entry n x i)*Y) ≤ _
  rw [one_mul]
  by_cases h : x ∈ region n
  · let k : Half n := ⟨x,h⟩
    obtain ⟨a,b⟩ := i
    have he : entry n x (a,b) = unitOp k (a,b) := entry_at k _
    rw [he,hs_left,← Matrix.mul_assoc,twin_adj,← twin_mul,unitOp_adj,Prod.swap_prod_mk,
      units_mul,ite_eq_left rfl]
    have hp : (twin (unitOp k (b,b)))ᴴ * twin (unitOp k (b,b)) = twin (unitOp k (b,b)) := by
      rw [twin_adj,← twin_mul,unitOp_adj,Prod.swap_prod_mk,units_mul,ite_eq_left rfl]
    have hh := hs_projection hp Y
    rwa [hs_left,← Matrix.mul_assoc,hp] at hh
  simpa [entry,h,twin_zero,hs] using hs_pos.nn Y

theorem row_mem (x : Cell) (h : x.1=0) :
    ∀ᶠ n in atTop, x.2 ∈ rows n := by
  filter_upwards [in_region_eventually h.ge] with n hn
  exact Finset.mem_image.mpr ⟨⟨x,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem amplified (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) : Surface (doubleG (gen u)) where
  good := fun n => (gen_good ht hu n).twice
  bounded := by
    rintro ⟨z,a,b⟩
    have ha := lattice_bounded (0,z) a
    have hb := lattice_bounded (0,z) a.swap
    cases b
    · exact (ha.sub hb).of_eventuallyEq (Eventually.of_forall fun n =>
        by simp [lattice,rawPlane,doubleA,doubleG,Generator.twice,gen,wall,sub_eq_add_neg,
          twin_add,twin_neg])
    exact (ha.add hb).of_eventuallyEq (Eventually.of_forall fun n =>
      by simp [lattice,rawPlane,doubleA,doubleG,Generator.twice,gen,wall,twin_add])
  stable := by
    rintro ⟨z,a,b⟩
    refine ⟨1/4 * (if b then 1 else 1-2*u),?_⟩
    filter_upwards [row_mem (0,z) rfl,bump_limit (0,z)] with n hn he
    exact ⟨Finset.mem_product.mpr ⟨hn,Finset.mem_univ _⟩,
      show strength u n (z,a,b) = _ by simp [strength,he]⟩

theorem lattice_touch (u : ℝ) (x : Cell) (i : Ind) : Touch (doubleG (gen u)) (lattice x i) := by
  refine ⟨{x.2} ×ˢ Finset.univ,?_⟩
  filter_upwards with n
  rintro ⟨z,a,b⟩ _ hn
  have hx : x ≠ (0,z) := by
    intro h
    apply hn
    simp [h]
  change Commute (twin (entry n x i)) (twin (wall n (z,a,b)))
  have he : Commute (entry n x i) (wall n (z,a,b)) := by
    unfold wall
    split
    · exact (entry_comm n hx _ _).add_right (entry_comm n hx _ _)
    exact (entry_comm n hx _ _).sub_right (entry_comm n hx _ _)
  rw [Commute,SemiconjBy,← twin_mul,← twin_mul,he.eq]

theorem lattice_links (u : ℝ) (x : Cell) (n : ℕ) :
    twin (incidentLinks u rawPlane x n) = incidentLinks u lattice x n := by
  simp only [incidentLinks,innerLinks,Pi.add_apply,twin_add,link,channel,Finset.sum_apply,
    Pi.smul_apply,Pi.mul_apply,
    twin_sum,twin_mul,twin_smul,lattice,doubleA]

theorem square (u : ℝ) : Square (doubleG (gen u)) u lattice where
  basis := by
    intro x hx
    filter_upwards [in_region_eventually hx] with n hn
    let k : Half n := ⟨x,hn⟩
    have he (a) : lattice x a n = twin (unitOp k a) := congrArg twin (entry_at k _)
    let dec : DecidableEq (Twice (Config (Half n))) := fun _ _ => Classical.propDecidable _
    refine ⟨?_,?_⟩
    · intro i j k' l
      simp only [he,← twin_mul,units_mul]
      split <;> simp [twin_zero]
    simp only [he,← twin_sum,units_sum]
    ext i j : 1
    cases i <;> cases j <;> simp [twin,diag2,Matrix.one_apply]
  zero := by
    intro x hx i
    filter_upwards with n
    have he : x ∉ region n := fun h => hx.not_ge (in_region.mp h).1
    simp [lattice,doubleA,rawPlane,entry,he,twin_zero]
  dis := by
    intro x _
    filter_upwards with n i j
    have he : x ≠ x+step false := by simp [step]
    simp only [Commute,SemiconjBy,lattice,doubleA,rawPlane,← twin_mul,(entry_comm n he i j).eq]
  touch := lattice_touch u
  bounded := lattice_bounded
  adj := fun x a => Eventually.of_forall fun n => (twin_adj _).trans (congrArg twin (entry_adj n x a))
  first := by
    rintro ⟨z,w⟩ hz a
    change z=0 at hz
    subst z
    refine ⟨1/4,by norm_num,?_⟩
    filter_upwards [row_mem (0,w) rfl,bump_limit (0,w)] with n hn he
    refine ⟨(w,a,true),Finset.mem_product.mpr ⟨hn,Finset.mem_univ _⟩,?_,?_⟩
    · change 1/4 ≤ strength u n (w,a,true)
      simp [strength,he]
    exact twin_add _ _
  edge := by
    intro x hx i
    filter_upwards [incident_limit u hx i] with n hn
    have hh := congrArg twin hn
    simp only [bracket,sub_eq_add_neg,twin_add,twin_mul,twin_neg,lattice_links] at hh
    exact hh

end Nematic.RP
