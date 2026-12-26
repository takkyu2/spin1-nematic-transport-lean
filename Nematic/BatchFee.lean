module

public import Nematic.BatchKey
public import Nematic.RadixCancel

/-!
# Absolute error bounds for the unmatched coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset

variable {ω : State} {v : ℕ → ℝ} {d w b k m i : ℕ} {a : Panel}

theorem expect_est (h : Local ω) (z : Drawing) :
    |Diagram.expect ω z| ≤ 3^z.n := by
  unfold Diagram.expect value run
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin z.n → C, (1 : ℝ) :=
      sum_le_sum fun _ _ => (Complex.abs_re_le_norm _).trans (h.bound _)
    _ = _ := by simp [C]

def measured (w b d m : ℕ) (a : Panel) :=
  decide (0 < b ∧ b+16 ≤ w ∧ b+d ≤ w ∧ a.n < 2^d ∧ m < 32768) &&
  checkGE w a.n (splash w a.n m) (extract w a.n a.data b 16) &&
  checkGE w a.n (small b w a.n a.data) (splash w a.n (1 <<< (b-1)))

def total (w b d : ℕ) (a : Panel) :=
  limb w (scan w (1 <<< d) (trim w a.n (small b w a.n a.data))) a.n

def fee (w b d m : ℕ) (a : Panel) :=
  (total w b d a - a.n * (1 <<< (b-1))) * 3^m

theorem total_eq (hw : 0 < w) (hb : b+d ≤ w) (ha : a.n < 2^d) :
    total w b d a = ∑ i ∈ range a.n, limb w a.data i % 2^b := by
  let x := trim w a.n (small b w a.n a.data)
  have hx (j : ℕ) (_ : j < 2^d) : limb w x j < 2^b := by
    unfold x
    rw [limb_trim]
    split
    next hj => rw [small_eq hw (by omega) hj]; exact Nat.mod_lt _ (by positivity)
    next => positivity
  rw [total,Nat.shiftLeft_eq,one_mul,scan_eq hw hb ha hx,sum_range_succ,limb_trim w a.n _ a.n,
    ite_eq_right (by omega),add_zero]
  exact sum_congr rfl fun i hi => by
    rw [limb_mod (mem_range.mp hi),small_eq hw (by omega) (mem_range.mp hi)]

theorem measured.row (h : measured w b d m a = true) (hi : i < a.n) :
    (2:ℕ)^(b-1) ≤ limb w a.data i % 2^b ∧ (limb w a.data i / 2^b)%65536 ≤ m ∧ m < 32768 := by
  simp only [measured,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hw,hd,ha,hm⟩,hg⟩,hf⟩ := h
  have hw' : 1 < w := by omega
  have hu := checkGE_spec hw' hf hi
  have hv := checkGE_spec hw' hg hi
  rw [Nat.shiftLeft_eq,one_mul,limb_splash (by omega) (Nat.pow_lt_pow_right (by decide)
     (show b-1 < w by omega)) hi,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide)
     (show b-1 < w-1 by omega)),small_eq (by omega) (by omega) hi] at hu
  refine ⟨hu.trans (Nat.mod_le ..),?_,hm⟩
  have hh : m < 2^w := (show m < 2^16 from by omega).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [limb_splash (by omega) hh hi,Radix.slice hi (by omega) hw] at hv
  have hp : (limb w a.data i / 2^b) % 2^16 < 2^(w-1) :=
    (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.mod_eq_of_lt hp] at hv
  exact hv.trans (Nat.mod_le ..)

theorem fee_bound (hl : Local ω) (hv : Reads ω k v)
    (h : measured w b d m a = true) : |a.cost w b v| ≤ (fee w b d m a:ℝ) := by
  have hd := h
  simp only [measured,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hb,hw,hd,ha,hm⟩,_⟩,_⟩ := hd
  let c (i : ℕ) := limb w a.data i % 2^b
  have hp : a.n * 2^(b-1) ≤ ∑ i ∈ range a.n, c i := by
    simpa using sum_le_sum (s:=range a.n) (f:=fun _ => 2^(b-1)) (g:=c)
      (fun i hi => (measured.row h (mem_range.mp hi)).1)
  rw [fee,total_eq (by omega) hd ha,Nat.shiftLeft_eq,one_mul,Nat.cast_mul,Nat.cast_sub hp]
  unfold Panel.cost
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ range a.n, ((c i:ℝ) - 2^(b-1)) * 3^m := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hf,hg,_⟩ := measured.row h (mem_range.mp hi)
      have hu : 0 ≤ (c i:ℝ) - 2^(b-1) := sub_nonneg.mpr (by exact_mod_cast hf)
      rw [abs_mul,abs_of_nonneg hu,hv _ (hg.trans_lt hm)]
      exact mul_le_mul_of_nonneg_left ((expect_est hl _).trans
        (pow_le_pow_right₀ (by norm_num) hg)) hu
    _ = _ := by
      rw [← Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      push_cast
      rfl


/-- Signed residuals: supply the two lists with positive magnitudes. -/
def within (w b d m budget : ℕ) (pos neg : Panel) :=
  measured w b d m pos && measured w b d m neg && neg.good w b &&
  decide (fee w b d m pos + fee w b d m neg ≤ budget)

theorem allow {pos neg : Panel} {budget : ℕ} (hl : Local ω) (hv : Reads ω k v)
    (h : within w b d m budget pos neg = true) :
    (pos.link w (neg.opposite w b)).cost w b v ≤ (budget:ℝ) := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hn⟩,hg⟩,hc⟩ := h
  have hu := hp
  simp only [measured,Bool.and_eq_true,decide_eq_true_eq] at hu
  rw [Panel.link_cost,Panel.opposite_cost _ hu.1.1.1 (by omega) hg]
  exact (add_le_add ((le_abs_self _).trans (fee_bound hl hv hp))
    ((neg_le_abs _).trans (fee_bound hl hv hn))).trans (by exact_mod_cast hc)

theorem reserve {r pos neg : Panel} {s : Sorting} {budget : ℕ}
    (hl : Local ω) (hv : Reads ω k v)
    (h : within w b d m budget pos neg = true)
    (hz : a.check w b (r.link w (pos.link w (neg.opposite w b))) s = true)
    (ha : 0 ≤ a.cost w b v) :
    0 ≤ r.cost w b v + budget := by
  rw [a.checked hz v,Panel.link_cost] at ha
  exact ha.trans (add_le_add le_rfl (allow hl hv h))


end Nematic.Batch
