module

public import Nematic.BatchData
public import Nematic.RadixSquare

/-!
# Signed columns with explicitly tracked size bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

open Finset

variable {w p b d n x y : ℕ} {f g : ℕ → ℤ}

def Stores (w p n x : ℕ) (f : ℕ → ℤ) :=
  ∀ j < n, |f j| < 2^(p-1) ∧ (limb w x j:ℤ) = f j + 2^(p-1)

theorem Stores.narrow (h : Stores w p n x f) (hp : 0 < p) (j) (hj : j<n) :
    limb w x j < 2^p := by
  obtain ⟨hv,he⟩ := h j hj
  have hl := (abs_lt.mp hv).2
  have ha : (2:ℤ)^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have : (limb w x j:ℤ) < 2^p := by omega
  exact_mod_cast this

theorem Stores.column (h : Stores w p n x f) (hw : 0<w) :
    (trim w n x:ℤ) = encode w n f + bias w p n := by
  rw [mod_row,← encode_nat,bias_eq hw,← encode_add]
  refine sum_congr rfl fun j hj => ?_
  simp only [(h j (mem_range.mp hj)).2]

theorem stores_of_encode (hp : 0 < p) (hw : p ≤ w)
    (h : ∀ j < n, |f j| < 2^(p-1)) :
    Stores w p n (write w p n (encode w n f)) f := by
  intro j hj
  exact ⟨h j hj,recover (hp.trans_le hw) hp hw h hj⟩

def resize (w p b n : ℕ) (c : ℤ) (x : ℕ) :=
  write w b n (c * ((trim w n x:ℤ) - bias w p n))

theorem Stores.resize {c : ℤ} (h : Stores w p n x f) (hp : 0<p) (hb : p ≤ b) (hw : b ≤ w)
    (hc : |c| ≤ 2^(b-p)) : Stores w b n (resize w p b n c x) (fun j => c*f j) := by
  have ht : 0<w := by omega
  have he : c * encode w n f = encode w n (fun j => c*f j) := by
    simp [encode,mul_sum,mul_assoc]
  rw [Batch.resize,h.column ht,add_sub_cancel_right,he]
  apply stores_of_encode (by omega) hw
  intro j hj
  rw [abs_mul]
  calc
    _ ≤ (2:ℤ)^(b-p) * |f j| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    _ < 2^(b-p)*2^(p-1) := mul_lt_mul_of_pos_left (h j hj).1 (by positivity)
    _ = _ := by rw [← pow_add,show b-p+(p-1)=b-1 by omega]

def choose (w d : ℕ) (a : Flag (2^d)) (x y : ℕ) :=
  select (ones w * widen d 16 w (extract 16 (2^d) a.x 0 1)) x y

theorem choose_eq (hw : 16 ≤ w) (a : Flag (2^d)) (i : Fin (2^d)) :
    limb w (choose w d a x y) i = if a.atRow i then limb w x i else limb w y i := by
  have ha (j) (hj : j<2^d) :
      limb w (widen d 16 w (extract 16 (2^d) a.x 0 1)) j =
      if a.atRow ⟨j,hj⟩ then 1 else 0 := by
    rw [widen_eq (by omega) hw hj,Radix.slice hj (by decide) (by decide)]
    unfold Flag.atRow
    rcases a.spec j hj with h|h <;> simp [h,ones,Nat.shiftLeft_eq]
  have hh (j) (hj : j<2^d) :
      ones w * limb w (widen d 16 w (extract 16 (2^d) a.x 0 1)) j < 2^w := by
    rw [ha j hj]
    split <;> simp [ones_lt (le_refl w)]
  have ht := limb_mul hh i.isLt
  rw [ha i i.isLt] at ht
  unfold choose
  split
  next h => exact when_set (by simpa [h] using ht) _ _
  next h => exact when_clear (by simpa [h] using ht) _ _

theorem Stores.choose (a : Flag (2^d)) (hw : 16 ≤ w) (hx : Stores w p (2^d) x f)
    (hy : Stores w p (2^d) y g) : Stores w p (2^d) (choose w d a x y)
      (fun i => if h : i<2^d then if a.atRow ⟨i,h⟩ then f i else g i else 0) := by
  intro j hj
  have he := choose_eq (x:=x) (y:=y) hw a ⟨j,hj⟩
  by_cases ha : a.atRow ⟨j,hj⟩
  · simp only [ha,ite_true] at he
    simpa [hj,ha,he] using hx j hj
  · simp only [ha,ite_false] at he
    simpa [hj,ha,he] using hy j hj

end Nematic.Batch
