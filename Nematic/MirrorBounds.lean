module

public import Nematic.MirrorJordan

/-!
# Uniform bounds and vanishing quadratic forms along growing finite cuts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


def Limited (f : ℕ → ℝ) := ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop, f n ≤ c
def Vanishes (f : ℕ → ℝ) := Tendsto f atTop (𝓝 0)

variable {f g : ℕ → ℝ}

theorem Limited.of_le (h : Limited f) (he : ∀ᶠ n in atTop, g n ≤ f n) : Limited g := by
  obtain ⟨c,hc,hh⟩ := h
  exact ⟨c,hc,by filter_upwards [hh,he] with n hn kn; exact kn.trans hn⟩

theorem Limited.add (h : Limited f) (k : Limited g) : Limited (fun n => f n + g n) := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨d,hd,hk⟩ := k
  exact ⟨c+d,add_nonneg hc hd,by filter_upwards [hh,hk] with n hn kn; exact add_le_add hn kn⟩

theorem Limited.mul (h : Limited f) {c : ℝ} (hc : 0 ≤ c) : Limited (fun n => c * f n) := by
  obtain ⟨d,hd,hh⟩ := h
  exact ⟨c*d,mul_nonneg hc hd,hh.mono fun _ hn => mul_le_mul_of_nonneg_left hn hc⟩

theorem Vanishes.limited (h : Vanishes f) : Limited f :=
  ⟨1,zero_le_one,((show Tendsto f atTop (𝓝 0) from h).eventually (gt_mem_nhds zero_lt_one)).mono
    fun _ hn => le_of_lt hn⟩

theorem Vanishes.mul (h : Vanishes f) (c : ℝ) : Vanishes (fun n => c * f n) := by
  simpa only [Vanishes,mul_zero] using (show Tendsto f atTop (𝓝 0) from h).const_mul c

theorem Vanishes.add (h : Vanishes f) (k : Vanishes g) : Vanishes (fun n => f n + g n) := by
  unfold Vanishes at *
  simpa only [add_zero] using h.add k

theorem Vanishes.sub (h : Vanishes f) (k : Vanishes g) : Vanishes (fun n => f n - g n) := by
  unfold Vanishes at *
  simpa only [sub_self] using h.sub k

theorem Vanishes.neg (h : Vanishes f) : Vanishes (fun n => -f n) := by
  unfold Vanishes at *
  simpa only [neg_zero] using h.neg

theorem Vanishes.congr (h : Vanishes f) (he : ∀ᶠ n in atTop, f n = g n) : Vanishes g :=
  (show Tendsto f atTop (𝓝 0) from h).congr' he

theorem Vanishes.squeeze (h : Vanishes f) (hn : ∀ n, 0 ≤ g n)
    (he : ∀ᶠ n in atTop, g n ≤ f n) : Vanishes g :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall hn) he

theorem Vanishes.finite_sum {α : Type} {F : α → ℕ → ℝ} {s : Finset α}
    (h : ∀ i ∈ s, Vanishes (F i)) : Vanishes (fun n => ∑ i ∈ s, F i n) := by
  unfold Vanishes at *
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum s h

theorem Vanishes.small (h : Vanishes f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, f n < c :=
  (show Tendsto f atTop (𝓝 0) from h).eventually (gt_mem_nhds hc)

theorem vanishes_of_lt (hn : ∀ n, 0 ≤ f n) (h : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, f n < c) :
    Vanishes f := by
  apply Metric.tendsto_nhds.mpr
  intro c hc
  filter_upwards [h c hc] with n hn'
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (hn n)]

variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℝ (V n)]
  {b : ∀ n, V n → V n → ℝ} {X Y : ∀ n, V n}

theorem cross_zero (h : ∀ n, Positive (b n))
    (hx : Vanishes (fun n => b n (X n) (X n))) (hy : Limited (fun n => b n (Y n) (Y n))) :
    Vanishes (fun n => b n (X n) (Y n)) := by
  obtain ⟨c,hc,he⟩ := hy
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [he,(hx.mul c).small (by positivity : 0 < r^2)] with n hn kn
  rw [Real.dist_eq,sub_zero]
  apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
  rw [sq_abs]
  exact ((h n).cs _ _).trans_lt
    ((mul_le_mul_of_nonneg_left hn ((h n).nn _)).trans_lt (by rwa [mul_comm]))

theorem add_bound (h : ∀ n, Positive (b n))
    (hx : Limited (fun n => b n (X n) (X n))) (hy : Limited (fun n => b n (Y n) (Y n))) :
    Limited (fun n => b n (X n + Y n) (X n + Y n)) :=
  ((hx.mul (by norm_num : (0:ℝ) ≤ 2)).add (hy.mul (by norm_num : (0:ℝ) ≤ 2))).of_le
    (Eventually.of_forall fun n => (h n).sum_le _ _)

theorem scale_bound (h : ∀ n, Positive (b n)) (t : ℝ)
    (hx : Limited (fun n => b n (X n) (X n))) :
    Limited (fun n => b n (t • X n) (t • X n)) :=
  (hx.mul (sq_nonneg t)).of_le (Eventually.of_forall fun n =>
    by rw [(h n).scale,(h n).scale',sq,mul_assoc])

end Nematic.RP
