module

public import Nematic.Contact
public import Nematic.Optical

/-!
# Symbols of the contact term and the excitation error
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


variable {k : ℕ} {c : Cell → ℝ}

theorem cube_move {z : Cell} (hz : z ∈ cube k) (a : Bool) :
    z+step a ∈ cube (k+1) ∧ z-step a ∈ cube (k+1) :=
  ⟨(grow_cube (Patch.start_mem hz a) (Finset.Subset.refl _)).2,
    (grow_cube (Patch.end_mem hz a) (Finset.Subset.refl _)).1⟩

theorem Short.lap (h : Short k c) : Short (k+1) (Nematic.lap c) := by
  intro z hz
  have h0 := h z fun he => hz (cube_mono (Nat.le_succ k) he)
  apply Finset.sum_eq_zero
  intro a _
  have hp := h (z+step a) fun he => hz (by simpa using (cube_move he a).2)
  have hm := h (z-step a) fun he => hz (by simpa using (cube_move he a).1)
  rw [h0,hp,hm]; ring

theorem shift_symbol (h : Short k c) (v : Cell) (w : Cell → ℝ)
    (hv : ∀ z ∈ cube k, z-v ∈ cube (k+1)) :
    (∑ z ∈ cube (k+1), w z * c (z+v)) = ∑ z ∈ cube k, w (z-v) * c z := by
  have hs : (cube k).image (· - v) ⊆ cube (k+1) := Finset.image_subset_iff.mpr hv
  rw [← Finset.sum_subset hs (fun z _ hz => ?_),
    Finset.sum_image (show Function.Injective (fun z => z-v) from fun _ _ he => sub_left_inj.mp he).injOn]
  · simp
  rw [h _ (fun he => hz (Finset.mem_image.mpr ⟨_,he,add_sub_cancel_right z v⟩)),mul_zero]

def dispersion (e : Spatial) (p : ℝ) := ∑ a, (2 - 2 * wave e p (step a))

theorem lap_symbol (h : Short k c) (e : Spatial) (p : ℝ) :
    symbol (k+1) e p (lap c) = dispersion e p * symbol k e p c := by
  simp only [symbol,dispersion,lap,Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_comm (s:=cube k)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h0 := shift_symbol h 0 (wave e p) (fun z hz => by simpa using cube_mono (Nat.le_succ _) hz)
  have hp := shift_symbol h (step a) (wave e p) (fun z hz => (cube_move hz a).2)
  have hm := shift_symbol h (-step a) (wave e p)
    (fun z hz => by simpa using (cube_move hz a).1)
  simp only [sub_zero,add_zero] at h0
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at hm
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm _ (2:ℝ),← Finset.mul_sum]
  rw [hp,hm,h0]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [wave_sub,wave_add]; ring

theorem short_point : Short 0 point := by
  intro z hz
  exact ite_eq_right fun h => hz (by simp [h,in_cube])

theorem point_symbol (e : Spatial) (p : ℝ) : symbol 1 e p (lap point) = dispersion e p := by
  rw [lap_symbol short_point]
  simp [symbol,point,mul_ite,Finset.sum_ite_eq',in_cube,wave,coord]

theorem tangent_dispersion {e : Spatial} (he : UnitDir e) :
    Tendsto (fun p => dispersion e p / p^2) (𝓝[>] 0) (𝓝 1) := by
  have hc : (∑ a, -2 * curvature e (step a)) = 1 := by
    simp only [Fintype.sum_bool,curvature,coord,step,Bool.false_eq_true,ite_true,ite_false,
      Int.cast_one,Int.cast_zero]
    unfold UnitDir at he
    linarith
  rw [← hc]
  simp only [dispersion,Finset.sum_div]
  apply tendsto_finsetSum
  intro a _
  exact ((wave_tangent e (step a)).const_mul (-2)).congr (fun _ => by ring)

theorem symbol_continuous (k : ℕ) (e : Spatial) (c : Cell → ℝ) :
    Continuous (fun p => symbol k e p c) := by
  unfold symbol wave
  fun_prop

theorem correction_limit {e : Spatial} (he : UnitDir e) (c : Cell → ℝ) :
    Tendsto (fun p => dispersion e p * (dispersion e p * symbol 1 e p c) / p^2)
      (𝓝[>] 0) (𝓝 0) := by
  have hd : Continuous (dispersion e) := by unfold dispersion wave; fun_prop
  have hz : dispersion e 0 = 0 := by simp [dispersion,wave]
  have h0 : Tendsto (dispersion e) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hz] using (hd.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  have hs := (symbol_continuous 1 e c).continuousWithinAt (x:=0) (s:=Set.Ioi 0)
  have ht := (tangent_dispersion he).mul (h0.mul hs.tendsto)
  rw [zero_mul,mul_zero] at ht
  exact ht.congr (fun _ => by ring)

end Nematic.Response
