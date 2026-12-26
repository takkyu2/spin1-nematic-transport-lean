module

public import Nematic.RadixLedger

/-!
# Combining tables of different lengths and checking their sums
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

structure Panel where
  n : ℕ
  data : ℕ

def Panel.cost (a : Panel) (w b : ℕ) (v : ℕ → ℝ) :=
  ∑ i ∈ range a.n, (((limb w a.data i % 2^b:ℕ):ℝ) - (2:ℝ)^(b-1)) *
    v (limb w a.data i / 2^b)

def Panel.link (w : ℕ) (a c : Panel) : Panel :=
  ⟨a.n+c.n,trim w a.n a.data ||| (c.data <<< (w*a.n))⟩

def Panel.sum (w : ℕ) : List Panel → Panel
  | [] => ⟨0,0⟩
  | a::as => a.link w (Panel.sum w as)

def Panel.fill (w b n : ℕ) : Panel := ⟨n,splash w n (1 <<< (b-1))⟩

def Panel.wrap (d x : ℕ) : Panel := ⟨2^d,x⟩

def Panel.verify (w b : ℕ) (a : Panel) (d : ℕ) (s : List (ℕ × ℕ)) :=
  decide (0<b ∧ b+d<w ∧ a.n ≤ 2^d) &&
    certify w b d (a.link w (Panel.fill w b (2^d-a.n))).data s

variable {w b d : ℕ} (v : ℕ → ℝ)

@[simp] theorem Panel.cost_wrap (d x : ℕ) : (Panel.wrap d x).cost w b v = tally w b d x v := rfl

@[simp] theorem Panel.link_cost (a c : Panel) :
    (a.link w c).cost w b v = a.cost w b v + c.cost w b v := by
  have ha (i : ℕ) (hi : i < a.n) : limb w (a.link w c).data i = limb w a.data i := by
    rw [link,limb_or,limb_mod hi,limb_left,ite_eq_right (by omega : ¬ a.n ≤ i),Nat.or_zero]
  have hc (i : ℕ) : limb w (a.link w c).data (a.n+i) = limb w c.data i := by
    rw [link,limb_or,limb_trim,ite_eq_right (by omega : ¬ a.n + i < a.n),limb_left,
      ite_eq_left (by omega : a.n ≤ a.n + i),Nat.add_sub_cancel_left,Nat.zero_or]
  unfold cost
  rw [show (a.link w c).n = a.n+c.n from rfl,sum_range_add]
  refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i _ => ?_)
  · rw [ha i (mem_range.mp hi)]
  · rw [hc]

theorem Panel.sum_cost (as : List Panel) :
    (Panel.sum w as).cost w b v = (as.map fun a => a.cost w b v).sum := by
  induction as with
  | nil => simp [sum,cost]
  | cons a as ih => rw [sum,link_cost,ih,List.map_cons,List.sum_cons]

@[simp] theorem Panel.fill_cost (hb : 0<b) (hw : b ≤ w) (n : ℕ) :
    (Panel.fill w b n).cost w b v = 0 := by
  have hl : (2:ℕ)^(b-1) < 2^b := pow_lt_pow_right₀ (by decide) (by omega)
  have ht := hl.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  refine sum_eq_zero fun i hi => ?_
  have hi' : i < n := mem_range.mp hi
  rw [fill,Nat.shiftLeft_eq,one_mul,limb_splash (hb.trans_le hw) ht hi',Nat.mod_eq_of_lt hl,
    Nat.cast_pow,Nat.cast_ofNat,sub_self,zero_mul]

theorem Panel.verified {a : Panel} {s : List (ℕ × ℕ)} (h : a.verify w b d s = true) :
    a.cost w b v = 0 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hb,hw,ha⟩,hc⟩ := h
  have hg := certified hw hb hc v
  let c := a.link w (Panel.fill w b (2^d-a.n))
  have he : c.n = 2^d := Nat.add_sub_of_le ha
  have hz : c.cost w b v = 0 := by
    rw [cost,he]
    exact hg
  rw [show c = _ from rfl,link_cost,fill_cost v hb (by omega),add_zero] at hz
  exact hz

end Nematic.Radix
