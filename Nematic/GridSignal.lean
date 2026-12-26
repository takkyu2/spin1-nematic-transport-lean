module

public import Nematic.SpinNorm
public import Nematic.EdgeWeights

/-!
# Applying the interaction graph estimate to truncated square dynamics
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {D : Domain} {S E : Finset Link} {J : ℝ}

def band (D : Domain) (J : ℝ) (S : Finset Link) := ∑ j ∈ S, piece D J j
def evolve (D : Domain) (J : ℝ) (F : Domain) (x : Cell) (A : Mat) :=
  flow (band D J (links F)) (localOp D x A)

theorem band_adj (h : S ⊆ links D) (J : ℝ) : IsSelfAdjoint (band D J S) :=
  adjoint_sum fun _ he => piece_adj (h he) J

theorem apart (D : Domain) (J : ℝ) (i j : Link) (hj : j ∉ links {i.1,tip i}) :
    Commute (piece D J i) (piece D J j) := by
  apply Commute.sum_left
  intro a _
  apply Commute.smul_left
  have he : sites (ends i a) = {i.1,tip i} := by ext; simp [ends,sites]
  exact (piece_comm (by rwa [he]) _ _).symm

theorem free_band (D : Domain) (J : ℝ) (S : Finset Link) (i : Link) :
    Commute (piece D J i) (band D J S-∑ j ∈ halo S i, piece D J j) := by
  rw [band,← Finset.sum_sdiff (inside_halo S i),add_sub_cancel_right]
  refine Commute.sum_right _ _ _ fun j hj => apart D J i j ?_
  exact fun he => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hj).1,he⟩)

def grid (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (x : Cell) (hs : S ⊆ E) (he : E ⊆ links D) :
    Net (Op (Space D)) Link where
  E := E
  term := piece D J
  H := band D J S
  halo := halo S
  w := weight x
  hn _ hi := bond_norm ht hu (he hi)
  hw _ _ := by unfold weight; positivity
  touch i _ := (inside_halo _ i).trans hs
  bound i _ := halo_card _ i
  rate _ _ _ hij := weight_step x hij
  outside i _ := ⟨(band_adj (hs.trans he) J).sub
    (band_adj ((inside_halo S i).trans (hs.trans he)) J),free_band ..⟩

theorem front (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) {A : Mat} (ha : scale A ≤ 2)
    (x : Cell) {F : Domain} (hf : region F ⊆ D) {t : ℝ} (htm : 0 ≤ t) (i : Link)
    (hi : i ∈ links (region F)) :
    weight x i * ‖ad (piece D J i) (evolve D J F x A t)‖ ≤ 12 * Real.exp (96*t) := by
  let g := grid ht hu x (links_mono (sub F)) (links_mono hf)
  refine g.propagate (B:=localOp D x A) (by norm_num) ?_ htm _ hi
  change ∀ j ∈ links (region F), weight x j * ‖ad (piece D J j) (localOp D x A)‖ ≤ 12
  intro j hj
  by_cases hh : j.1=x ∨ tip j=x
  · have h0 : depth x j = 0 := by
      rcases hh with h|h <;> simp [depth,h,dist]
    rw [weight,h0,pow_zero,one_mul]
    apply (ad_bound ..).trans
    have hn := bond_norm ht hu (links_mono hf hj)
    have hb := (local_norm D x A).trans ha
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn zero_le_two) (norm_nonneg _)).trans
    linarith
  rw [not_or] at hh
  rw [ad,(piece_remote D J j x A hh.1 hh.2).eq,sub_self,norm_zero,mul_zero]
  norm_num

end Nematic.Velocity
