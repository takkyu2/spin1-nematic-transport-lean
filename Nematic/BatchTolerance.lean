module

public import Nematic.RadixTolerance
public import Nematic.BatchAudit

/-!
# A scalar tolerance replaces the vector of small residuals
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

open Finset

variable {b d w x q k m j : ℕ} {v : ℕ → ℝ} {ω : State}

def bounded (w b d m q x : ℕ) (s : List (ℕ × ℕ)) :=
  let n := 1 <<< d
  let a := route w d s x
  checkGE w n (splash w n m) (extract w n a b 16) &&
  slack w n q (extract w n a b (w-b)) (small b w n a) (splash w n (1 <<< (b-1)))

def quota (d m q : ℕ) := 2^d * (q * (3^m + 3^m))

theorem bounded_spec {s : List (ℕ × ℕ)} (hl : Local ω) (hv : Reads ω k v)
    (hb : 0 < b) (hw : b+d+2 ≤ w) (hpos : b+16 ≤ w)
    (hm : m < 32768) (hq : q < 2^b) (h : bounded w b d m q x s = true) :
    tally w b d x v ≤ (quota d m q:ℝ) := by
  let n := 2^d
  let a := route w d s x
  let key := extract w n a b (w-b)
  let X := small b w n a
  let Y := splash w n (2^(b-1))
  have h' : 0 < w := by omega
  have hb' : (2:ℕ)^(b-1) < 2^b := pow_lt_pow_right₀ (by decide) (by omega)
  have h₁ : ∀ i < n, limb w X i < 2^b := by
    intro i hi
    rw [small_eq h' (by omega) hi]
    exact Nat.mod_lt _ (by positivity)
  have h₂ : ∀ i < n, limb w Y i < 2^b := by
    intro i hi
    rw [limb_splash h' (hb'.trans (pow_lt_pow_right₀ (by decide) (by omega))) hi]
    exact hb'
  simp only [bounded,Nat.shiftLeft_eq,one_mul,Bool.and_eq_true] at h
  have hx (i : ℕ) (hi : i < n) :
      limb w key i = limb w a i / 2^b := by
    have hr : limb w a i / 2^b < 2^(w-b) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,Nat.sub_add_cancel (by omega)]
      exact Radix.lt ..
    rw [Radix.slice hi h' (by omega),Nat.mod_eq_of_lt hr]
  have hf (i : ℕ) (hi : i < n) : |v (limb w key i)| ≤ 3^m := by
    rw [hx i hi]
    have hg := checkGE_spec (by omega : 1<w) h.1 hi
    have hh : m < 2^w := (show m < 2^16 from by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [limb_splash h' hh hi,Radix.slice hi h' hpos] at hg
    have hp : (limb w a i / 2^b) % 2^16 < 2^(w-1) :=
      (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.mod_eq_of_lt hp] at hg
    have hle : (limb w a i / 2^b) % 65536 ≤ m := hg.trans (Nat.mod_le ..)
    rw [hv _ (hle.trans_lt hm)]
    exact (expect_est hl _).trans (pow_le_pow_right₀ (by norm_num) hle)
  let z := fun i => (limb w X i:ℝ) - (limb w Y i:ℝ)
  have ht (i : ℕ) (hi : i < n) :
      |∑ j ∈ range (i+1), z j| ≤ (q:ℝ) ∨
      (i+1 < n ∧ limb w key i = limb w key (i+1)) := by
    rw [show ∑ j ∈ range (i+1), z j = (∑ j ∈ range (i+1), (limb w X j:ℝ)) -
      ∑ j ∈ range (i+1), (limb w Y j:ℝ) from sum_sub_distrib _ _]
    exact slack_spec hw hq h₁ h₂ h.2 hi
  have hs : ∑ i ∈ range n, z i * v (limb w key i) ≤ (quota d m q:ℝ) := by
    rw [quota]
    push_cast
    simpa only [n,Nat.cast_pow,Nat.cast_ofNat] using
      telescope_error (Nat.cast_nonneg q) (by positivity) ht v hf
  unfold tally
  let g := fun t : ℕ => ((t % 2^b:ℕ) - (2:ℝ)^(b-1)) * v (t / 2^b)
  rw [← route_sum h' d s x g]
  apply le_of_eq_of_le _ hs
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  rw [hx i hi]
  simp only [z,X,Y,small_eq h' (by omega : b ≤ w) hi,limb_splash h'
    (hb'.trans (pow_lt_pow_right₀ (by decide) (by omega))) hi,Nat.cast_pow,Nat.cast_ofNat]
  rfl

def slackPanel (w b m q : ℕ) (p : Panel) (s : Sorting) :=
  decide (0<b ∧ b+s.d+2 ≤ w ∧ b+16 ≤ w ∧ m < 32768 ∧ q < 2^b ∧ p.n ≤ 2^s.d) &&
  bounded w b s.d m q (p.link w (Panel.fill w b (2^s.d-p.n))).data s.controls

theorem slackPanel_spec {p : Panel} {s : Sorting} (hl : Local ω) (hv : Reads ω k v)
    (h : slackPanel w b m q p s = true) :
    p.cost w b v ≤ (quota s.d m q:ℝ) := by
  simp only [slackPanel,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,hw,ht,hm,hq,hp⟩,hc⟩ := h
  let c := p.link w (Panel.fill w b (2^s.d-p.n))
  have he : c.n = 2^s.d := Nat.add_sub_of_le hp
  have hz : c.cost w b v ≤ (quota s.d m q:ℝ) := by
    rw [Panel.cost,he]
    exact bounded_spec hl hv hb hw ht hm hq hc
  rw [show c = _ from rfl,Panel.link_cost,Panel.fill_cost v hb (by omega),add_zero] at hz
  exact hz

def Audit.permit (w b d m q budget : ℕ) (a r : Panel) (u : Audit) :=
  let c := r.link w (u.pos.link w (u.neg.opposite w b))
  let rate := quota u.order.d m q
  within w b d m (budget-rate) u.pos u.neg && decide (rate ≤ budget) &&
    c.good w b && slackPanel w b m q (a.link w (c.opposite w b)) u.order

theorem Audit.tolerance (hl : Local ω) (hv : Reads ω k v) {a r : Panel} {u : Audit}
    {budget : ℕ} (h : u.permit w b d m q budget a r = true) :
    a.cost w b v ≤ r.cost w b v + budget := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hg⟩,hc⟩ := h
  have hx := slackPanel_spec hl hv hc
  simp only [slackPanel,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [Panel.link_cost,Panel.opposite_cost _ hc.1.1 (by omega) hg,Panel.link_cost] at hx
  have hz := allow hl hv ha
  rw [Nat.cast_sub hb] at hz
  linarith only [hz,hx]


/-- Exact cancellation fails by one unit at the boundary of the first run. -/
example : bounded 24 4 2 2 1 0x00002a00001500002600001c [(1,2)] = true := by decide +kernel
example : bounded 24 4 2 2 0 0x00002a00001500002600001c [(1,2)] = false := by decide +kernel
example : bounded 24 4 2 1 1 0x00002a00001500002600001c [(1,2)] = false := by decide +kernel

end Nematic.Batch
