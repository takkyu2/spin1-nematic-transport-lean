module

public import Nematic.GridSignal

/-!
# Error of truncating the dynamics at the edge of a square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {D F : Domain} {x y : Cell} {J : ℝ} {A : Mat}

theorem both_mem {i : Link} (hi : i ∈ links F) : i.1 ∈ region F ∧ tip i ∈ region F :=
  ⟨(edge (⟨i,hi⟩ : links F)).1.property,(edge (⟨i,hi⟩ : links F)).2.property⟩

theorem supported (h : x ∈ F) (D : Domain) (J : ℝ) (A : Mat) (t : ℝ) (hy : y ∉ region F)
    (B : Mat) : Commute (evolve D J F x A t) (localOp D y B) := by
  apply flow_comm _ (local_pair_comm D x y A B (by rintro rfl; exact hy (sub F h)))
  refine Commute.sum_left _ _ _ fun i hi => piece_remote D J i y B ?_ ?_
  · exact fun he => hy (he ▸ (both_mem hi).1)
  exact fun he => hy (he ▸ (both_mem hi).2)

theorem evolve_mem (h : x ∈ F) (hf : region F ⊆ D) (J : ℝ) (A : Mat) (t : ℝ) :
    evolve D J F x A t ∈ interior (core D) := by
  intro i hi a
  have he := supported h D J A t (show i.val ∉ region F from fun he => hi (hf he))
    (Matrix.single a.1 a.2 1)
  rw [localOp_eq,put_single,one_smul] at he
  exact he

theorem far (h : x ∈ F) (D : Domain) (J : ℝ) (A : Mat) (t : ℝ) {i : Link}
    (hi : i ∉ links (region F)) : Commute (piece D J i) (evolve D J F x A t) := by
  rw [touching,not_or] at hi
  apply Commute.symm
  refine flow_comm ?_ (piece_remote D J i x A
    (fun he => hi.1 (he.symm ▸ sub _ h)) (fun he => hi.2 (he.symm ▸ sub _ h))).symm _
  refine Commute.sum_left _ _ _ fun j hj => apart D J j i ?_
  intro ht
  exact (not_or.mpr hi) <| touching.mp <| links_mono
    (show {j.1,tip j} ⊆ region F from Finset.insert_subset (both_mem hj).1
      (Finset.singleton_subset_iff.mpr (both_mem hj).2)) ht

theorem omitted (h : x ∈ F) (hf : region F ⊆ D) (J : ℝ) (A : Mat) (t : ℝ) :
    let B := evolve D J F x A t
    delta (energy D J) B - ad (band D J (links F)) B =
    ∑ i ∈ links (region F) \ links F, ad (piece D J i) B := by
  dsimp only
  rw [delta_pieces,band,ad_sum,← Finset.sum_subset (links_mono hf)
    (fun i _ hn => show delta (piece D J i) (evolve D J F x A t) = 0 from
      sub_eq_zero.mpr (far h D J A t hn).eq)]
  exact sub_eq_iff_eq_add.mpr (Finset.sum_sdiff (f:=fun i => ad (piece D J i) (evolve D J F x A t))
    (links_mono (sub F))).symm

def toll (r : ℕ) (T : ℝ) := 4*(2*r+3:ℝ)^2 * (12*Real.exp (96*T)/2^r)

theorem truncation (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (ha : scale A ≤ 2)
    {r : ℕ} (hf : region (box x r) ⊆ D) {t T : ℝ} (htm : 0 ≤ t) (htT : t ≤ T) :
    let B := evolve D J (box x r) x A t
    ‖delta (energy D J) B - ad (band D J (links (box x r))) B‖ ≤ toll r T := by
  dsimp only
  rw [omitted (origin_mem x r) hf]
  apply (norm_sum_le ..).trans
  let S := links (region (box x r)) \ links (box x r)
  calc
    _ ≤ ∑ _i ∈ S, 12*Real.exp (96*T)/2^r := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right (weight_edge hn) (norm_nonneg _)).trans
        ((front ht hu ha x hf htm i hi).trans (by gcongr))
    _ ≤ _ := by
      have he : S.card ≤ 4*(2*r+3)^2 :=
        (Finset.card_le_card Finset.sdiff_subset).trans (shell_card x r)
      rw [Finset.sum_const,nsmul_eq_mul,toll]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)

end Nematic.Velocity
