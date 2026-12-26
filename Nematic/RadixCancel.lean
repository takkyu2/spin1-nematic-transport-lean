module

public import Nematic.RadixPanel
public import Nematic.RadixOuter

/-!
# Opposite signs, exact cancellation and padding
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {w b n x : ℕ}

def holds (w n x : ℕ) := trim w n x == splash w n (ones w)
def checkGE (w n x y : ℕ) := holds w n (geMask (w-1) n x y)

theorem holds_spec (hw : 0<w) (h : holds w n x = true) {i : ℕ} (hi : i<n) :
    limb w x i = ones w := by
  rw [← limb_mod hi,eq_of_beq h,limb_splash hw (ones_lt le_rfl) hi]

theorem checkGE_spec {y : ℕ} (hw : 1<w) (h : checkGE w n x y = true) {i : ℕ} (hi : i<n) :
    limb w y i % 2^(w-1) ≤ limb w x i % 2^(w-1) := by
  have hh := holds_spec (by omega : 0<w) h hi
  unfold checkGE at h
  change limb w (geMask (w-1) n x y) i = ones w at hh
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  rw [Nat.succ_sub_one,geMask_eq hi] at hh
  split at hh
  next hx => exact hx
  next =>
    have hh' : 1 < (2:ℕ)^a.succ := one_lt_pow₀ (by decide) (Nat.succ_ne_zero _)
    rw [ones_eq] at hh
    omega

def Panel.good (w b : ℕ) (a : Panel) :=
  checkGE w a.n (small b w a.n a.data) (splash w a.n 1)

def Panel.opposite (w b : ℕ) (a : Panel) : Panel :=
  let l := small b w a.n a.data
  let t := trim w a.n (splash w a.n (1 <<< b)) - trim w a.n l
  ⟨a.n,(trim w a.n a.data - trim w a.n l) + t⟩

variable (a : Panel)

theorem Panel.has_value (hb : 0 < b) (hw : b < w) (ha : a.good w b = true)
    {j : ℕ} (hj : j < a.n) : 1 ≤ limb w a.data j % 2^b := by
  have hg := checkGE_spec (by omega : 1<w) ha hj
  rw [limb_splash (by omega) (one_lt_pow₀ (by decide) (by omega)) hj,
    Nat.mod_eq_of_lt (show 1 < (2:ℕ)^(w-1) from one_lt_pow₀ (by decide) (by omega)),
    small_eq (by omega) hw.le hj] at hg
  exact (hg.trans (Nat.mod_le ..))

theorem Panel.opposite_eq (hb : 0 < b) (hw : b < w) (ha : a.good w b = true)
    {j : ℕ} (hj : j<a.n) :
    limb w (a.opposite w b).data j % 2^b = 2^b - limb w a.data j % 2^b ∧
    limb w (a.opposite w b).data j / 2^b = limb w a.data j / 2^b := by
  let l := small b w a.n a.data
  let t := splash w a.n (2^b)
  have ht (i) (hi : i<a.n) : limb w t i = 2^b :=
    limb_splash (by omega) (pow_lt_pow_right₀ (by decide) hw) hi
  have hl (i) (hi : i<a.n) : limb w l i = limb w a.data i % 2^b :=
    small_eq (by omega) hw.le hi _
  have h₁ (i) (hi : i<a.n) : limb w l i ≤ limb w a.data i := by rw [hl _ hi]; exact Nat.mod_le ..
  have h₂ (i) (hi : i<a.n) : limb w l i ≤ limb w t i := by
    rw [ht i hi,hl i hi]
    exact (Nat.mod_lt _ (by positivity)).le
  have he (i) (hi : i<a.n) : limb w (trim w a.n a.data - trim w a.n l) i +
      limb w (trim w a.n t - trim w a.n l) i =
      (2^b - limb w a.data i % 2^b) + 2^b * (limb w a.data i/2^b) := by
    rw [limb_sub h₁ hi,limb_sub h₂ hi,ht _ hi,hl _ hi,add_comm,add_right_inj]
    have := Nat.mod_add_div (limb w a.data i) (2^b)
    omega
  have hl' (i) (hi : i<a.n) : 2^b - limb w a.data i % 2^b < 2^b := by
    have := a.has_value hb hw ha hi
    have hp : (0:ℕ)<2^b := by positivity
    omega
  have h₃ (i) (hi : i<a.n) : limb w (trim w a.n a.data - trim w a.n l) i +
      limb w (trim w a.n t - trim w a.n l) i < 2^w := by
    have hq : limb w a.data i / 2^b < 2^(w-b) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel hw.le]
      exact lt ..
    rw [he _ hi,show (2:ℕ)^w = 2^b * 2^(w-b) by rw [← pow_add,Nat.add_sub_of_le hw.le]]
    exact fits (hl' _ hi) hq
  rw [opposite,Nat.shiftLeft_eq,one_mul,limb_add h₃ hj,he j hj]
  exact address (hl' j hj) _

theorem Panel.opposite_cost (hb : 0 < b) (hw : b < w) (ha : a.good w b = true)
    (v : ℕ → ℝ) : (a.opposite w b).cost w b v = -a.cost w b v := by
  rw [cost,cost,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hr⟩ := a.opposite_eq hb hw ha (mem_range.mp hi)
  have hz : (2:ℝ)^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hb]
  rw [hl,hr,Nat.cast_sub (Nat.mod_lt _ (by positivity)).le,Nat.cast_pow,Nat.cast_ofNat,hz]
  ring


structure Sorting where
  d : ℕ
  controls : List (ℕ × ℕ)

def Panel.check (w b : ℕ) (a r : Panel) (s : Sorting) :=
  r.good w b && (a.link w (r.opposite w b)).verify w b s.d s.controls

theorem Panel.checked {r : Panel} {s : Sorting} (h : a.check w b r s = true)
    (v : ℕ → ℝ) : a.cost w b v = r.cost w b v := by
  rw [check,Bool.and_eq_true] at h
  have he := Panel.verified v h.2
  have hp := h.2
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hp
  rw [link_cost,opposite_cost _ hp.1.1 (by omega) h.1,← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

theorem Panel.weaken {r : Panel} {s : Sorting} (h : a.check w b r s = true)
    (v : ℕ → ℝ) (h0 : 0 ≤ a.cost w b v) : 0 ≤ r.cost w b v := by
  rwa [← a.checked h v]

theorem Panel.join_nn {c : Panel} (v : ℕ → ℝ)
    (ha : 0 ≤ a.cost w b v) (hc : 0 ≤ c.cost w b v) :
    0 ≤ (a.link w c).cost w b v := by
  rw [link_cost]
  exact add_nonneg ha hc


end Nematic.Radix
