module

public import Nematic.LightCone

/-!
# Exponential edge weights and the boundary of a finite square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


def dist (x y : Cell) := max (x.1-y.1).natAbs (x.2-y.2).natAbs
def depth (x : Cell) (e : Link) := min (dist x e.1) (dist x (tip e))
def box (x : Cell) (r : ℕ) := (cube r).map (Equiv.addLeft x).toEmbedding
def halo (S : Finset Link) (i : Link) := S ∩ links {i.1,tip i}
def weight (x : Cell) (i : Link) := (2:ℝ)^depth x i

variable {x y : Cell} {r : ℕ} {i j : Link} {S : Finset Link}

theorem mem_box : y ∈ box x r ↔ dist x y ≤ r := by
  have he : y ∈ box x r ↔ y-x ∈ cube r := by
    rw [box,Finset.mem_map]
    simp only [Equiv.coe_toEmbedding,Equiv.coe_addLeft]
    constructor
    · rintro ⟨w,hw,rfl⟩;simpa
    exact fun h => ⟨_,h,by simp⟩
  rw [he,in_cube,dist]
  simp only [Prod.fst_sub,Prod.snd_sub]
  omega

theorem origin_mem (x : Cell) (r : ℕ) : x ∈ box x r := by simp [mem_box,dist]

theorem endpoints (x : Cell) (e : Link) :
    dist x e.1 ≤ dist x (tip e)+1 ∧ dist x (tip e) ≤ dist x e.1+1 := by
  unfold dist tip step
  cases h : e.2 <;> simp <;> omega

theorem collar (x : Cell) (r : ℕ) : region (box x r) ⊆ box x (r+1) := by
  intro z hz
  rw [region,Finset.mem_union,Finset.mem_union] at hz
  rcases hz with hz|hz|hz
  · exact mem_box.mpr ((mem_box.mp hz).trans (Nat.le_succ r))
  all_goals
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hz
    rw [touching,mem_box,mem_box] at he
    have hh := endpoints x e
    rw [mem_box]; omega

theorem shell_card (x : Cell) (r : ℕ) :
    (links (region (box x r))).card ≤ 4*(2*r+3)^2 := by
  refine (links_card _).trans (Nat.mul_le_mul_left _ ((Finset.card_le_card (collar x r)).trans ?_))
  rw [box,Finset.card_map,cube_card]
  exact le_of_eq (by ring)

theorem links_mono {D F : Domain} (h : D ⊆ F) : links D ⊆ links F :=
  fun _ he => touching.mpr ((touching.mp he).imp (@h _) (@h _))

theorem inside_halo (S : Finset Link) (i : Link) : halo S i ⊆ S := Finset.inter_subset_left

theorem halo_card (S : Finset Link) (i : Link) : (halo S i).card ≤ 8 := by
  apply le_trans (Finset.card_le_card (Finset.inter_subset_right (s₁:=S)))
  apply le_trans (links_card _)
  have he : ({i.1,tip i} : Finset Cell).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  omega

theorem weight_step (x : Cell) (h : j ∈ halo S i) : weight x i ≤ 2 * weight x j := by
  have he : depth x i ≤ depth x j+1 := by
    unfold depth
    have hj := endpoints x j
    have hh := (Finset.mem_inter.mp h).2
    simp only [touching,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with (he|he)|(he|he) <;> rw [he] at hj ⊢ <;> omega
  rw [weight,weight,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) he

theorem weight_edge (hi : i ∉ links (box x r)) : (2:ℝ)^r ≤ weight x i := by
  rw [touching,mem_box,mem_box,not_or] at hi
  exact pow_le_pow_right₀ (by norm_num) (show r ≤ depth x i by unfold depth; omega)

end Nematic.Velocity
