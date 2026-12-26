module

public import Nematic.WindowShift

/-!
# Uniform passage from windows to the full torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {L M N : ℕ} {J K : ℝ} {m : Table (Site L)} {r : ℝ}

theorem dist_block {f g : Site M → ℝ} (h : ∀ i, dist (f i) (g i) ≤ r) :
    dist (block M f) (block M g) ≤ r := by
  rw [dist_eq_norm,show block M f - block M g = block M (fun i => f i - g i) by
    simp only [block,smul_sub,Finset.sum_sub_distrib]]
  refine (norm_block ..).trans ?_
  rw [← block_const M r]
  exact block_le _ fun i => by simpa only [dist_eq_norm] using h i

theorem block_comm (M N : ℕ) (f : Site M → Site N → ℝ) :
    block M (fun i => block N (f i)) = block N (fun j => block M (fun i => f i j)) := by
  simp only [block,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem avg_comm (M N : ℕ) (v : Site L → ℝ) (x : Site L) :
    avg M (avg N v) x = avg N (avg M v) x := by
  unfold avg
  rw [block_comm]
  simp only [embed,add_right_comm x (project L (liftSite M _))]

theorem avg_self (v : Site L → ℝ) (x : Site L) : avg L v x = block L v := by
  simp only [avg,embed_self]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun j => (volume L)⁻¹ • v j)

theorem side_mono (h : M ≤ N) : side M ≤ side N := by
  unfold side
  exact_mod_cast Nat.add_le_add_right h _

theorem err_mono (J K : ℝ) (h : M ≤ N) : err J K N ≤ err J K M :=
  Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) (side_pos M) (side_mono h))

theorem adjacent (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (x : Site L)
    (h' : side N ≤ 4*side M) (w : Word (Site L)) :
    dist (avg M (probe m w) x) (avg N (avg M (probe m w)) x) ≤ err J K M := by
  conv_lhs => rw [← block_const N (avg M (probe m w) x)]
  exact dist_block fun i => shift_bound hL hk ht hu hm h x i h' w

theorem compare_adjacent (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (hmn : M ≤ N) (h : N ≤ L) (x : Site L)
    (h' : side N ≤ 4*side M) (w : Word (Site L)) :
    dist (avg M (probe m w) x) (avg N (probe m w) x) ≤ 2 * err J K M := by
  have ha := adjacent hL hk ht hu hm (hmn.trans h) x h' w
  have hb := adjacent hL hk ht hu hm h x
    (show side M ≤ 4*side N by linarith [side_mono hmn,side_pos N]) w
  rw [avg_comm,dist_comm] at hb
  rw [two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add ha (hb.trans (err_mono J K hmn)))

theorem err_four (J K : ℝ) (M : ℕ) : err J K (4*M+9) = err J K M / 2 := by
  have he : side (4*M+9) = 4 * side M := by unfold side; push_cast; ring
  unfold err
  rw [he,mul_comm 4,← div_div,Real.sqrt_div (div_nonneg (by positivity) (side_pos _).le)]
  have hh : Real.sqrt 4 = 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hh]

theorem global_bound {M : ℕ} (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (h : M ≤ L) (x : Site L) (w : Word (Site L)) :
    dist (avg M (probe m w) x) (block L (probe m w)) ≤ 4 * err J K M := by
  have he : side (4*M+9) = 4 * side M := by unfold side; push_cast; ring
  by_cases hn : 4*M+9 ≤ L
  · have ha := compare_adjacent hL hk ht hu hm (by omega : M ≤ 4*M+9) hn x he.le w
    have hb := global_bound hL hk ht hu hm hn x w
    rw [err_four] at hb
    exact (dist_triangle _ _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have ha := compare_adjacent hL hk ht hu hm h le_rfl x
    ((side_mono (le_of_not_ge hn)).trans he.le) w
  rw [avg_self] at ha
  have hp : 0 ≤ err J K M := Real.sqrt_nonneg _
  linarith
termination_by L-M
decreasing_by omega

theorem err_limit (J K : ℝ) : Tendsto (fun M => 4 * err J K M) atTop (𝓝 0) := by
  have hs : Tendsto side atTop atTop :=
    tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  simpa only [err,Real.sqrt_zero,mul_zero] using
    ((tendsto_const_nhds (x:=16 * Real.sqrt (costScale J K))).div_atTop hs).sqrt.const_mul 4

end Nematic.Loops
