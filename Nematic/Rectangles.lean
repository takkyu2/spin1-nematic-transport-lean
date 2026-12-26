module

public import Nematic.WindowVariance

/-!
# Dyadic growth of square and rectangular windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


def corners : ℕ × ℕ ↪ Cell where
  toFun p := (p.1,p.2)
  inj' := by rintro ⟨a,b⟩ ⟨c,d⟩; simp

def rect (w h : ℕ) := (Finset.range w ×ˢ Finset.range h).map corners
def line (w : ℕ) := rect w 1

variable {w h : ℕ} {x : Cell} {J : ℝ} {ω : State} {A : Mat}

theorem rect_card (w h : ℕ) : (rect w h).card = w*h := by simp [rect]

theorem rect_mem : x ∈ rect w h ↔ 0 ≤ x.1 ∧ x.1 < w ∧ 0 ≤ x.2 ∧ x.2 < h := by
  rw [rect,Finset.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩,hi,rfl⟩
    simpa [corners] using hi
  intro hx
  exact ⟨(x.1.toNat,x.2.toNat),by simp;omega,by ext <;> simp [corners] <;> omega⟩

theorem rect_sum {Y : Type} [AddCommMonoid Y] (w h : ℕ) (f : Cell → Y) :
    (∑ x ∈ rect w h, f x) = ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range h, f (i,j) := by
  rw [rect,Finset.sum_map,Finset.sum_product]
  rfl

theorem line_sum {Y : Type} [AddCommMonoid Y] (w : ℕ) (f : Cell → Y) :
    (∑ x ∈ line w, f x) = ∑ i ∈ Finset.range w, f (i,0) := by
  simp [line,rect_sum]

theorem rect_pos (hw : 0 < w) (hh : 0 < h) : (rect w h).Nonempty :=
  ⟨0,rect_mem.mpr (by simp [hw,hh])⟩

theorem mem_shift {F : Domain} {z : Cell} : x ∈ shift F z ↔ x-z ∈ F := by
  rw [shift,Finset.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa
  exact fun h => ⟨_,h,sub_add_cancel ..⟩

theorem right (w h : ℕ) :
    Disjoint (rect w h) (shift (rect w h) (w • step false)) ∧
    rect w h ∪ shift (rect w h) (w • step false) = rect (2*w) h := by
  constructor
  · rw [Finset.disjoint_left]
    intro y
    simp [mem_shift,rect_mem,step]; omega
  ext y
  simp [mem_shift,rect_mem,step]; omega

theorem up (w h : ℕ) :
    Disjoint (rect w h) (shift (rect w h) (h • step true)) ∧
    rect w h ∪ shift (rect w h) (h • step true) = rect w (2*h) := by
  constructor
  · rw [Finset.disjoint_left]
    intro y
    simp [mem_shift,rect_mem,step]; omega
  ext y
  simp [mem_shift,rect_mem,step]; omega

theorem rect_square (L : ℕ) : rect (L+3) (L+3) = square L := by
  ext y
  rw [rect_mem,square,Finset.mem_image]
  constructor
  · intro h
    refine ⟨(⟨y.1.toNat,by omega⟩,⟨y.2.toNat,by omega⟩),Finset.mem_univ _,?_⟩
    change ((y.1.toNat:ℤ),(y.2.toNat:ℤ)) = y
    exact Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.2.1)
  rintro ⟨i,_,rfl⟩
  have h1 := i.1.val_lt
  have h2 := i.2.val_lt
  dsimp only
  omega

def Clear (ω : State) (A : Mat) :=
  Tendsto (fun n => variance ω A (rect n n)) atTop (𝓝 0)

variable (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (ha : Probe A)
include hm ht hu ha

theorem grow_right (hw : 0 < w) (hh : 0 < h) :
    variance ω A (rect w h) ≤ variance ω A (rect (2*w) h) + 7/(2*h:ℝ) := by
  have he := double_variance hm ht hu ha _ (rect_pos hw hh) _ _ (right w h).1
  rw [(right w h).2,rect_card,Nat.cast_mul] at he
  exact he.trans_eq (by congr 1;field_simp)

theorem grow_up (hw : 0 < w) (hh : 0 < h) :
    variance ω A (rect w h) ≤ variance ω A (rect w (2*h)) + 7/(2*w:ℝ) := by
  have he := double_variance hm ht hu ha _ (rect_pos hw hh) _ _ (up w h).1
  rw [(up w h).2,rect_card,Nat.cast_mul] at he
  exact he.trans_eq (by congr 1;field_simp)

theorem doubling (hw : 0 < w) :
    variance ω A (rect w w) - 21/(2*w:ℝ) ≤
      variance ω A (rect (2*w) (2*w)) - 21/(2*(2*w:ℕ):ℝ) := by
  have h1 := grow_right hm ht hu ha hw hw
  have h2 := grow_up hm ht hu ha (show 0 < 2*w by omega) hw
  rw [Nat.cast_mul,Nat.cast_ofNat] at h2 ⊢
  field_simp at h1 h2 ⊢
  linarith only [h1,h2]

theorem square_bound (hc : Clear ω A) (hw : 0 < w) :
    variance ω A (rect w w) ≤ 21/(2*w:ℝ) := by
  have h : Tendsto (fun n : ℕ => 2^n*w) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right _ hw)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
  have he : Tendsto (fun l : ℕ => 21/(2*l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  apply sub_nonpos.mp
  have hv := ((show Tendsto _ atTop _ from hc).sub he).comp h
  rw [sub_zero] at hv
  apply ge_of_tendsto hv
  apply Eventually.of_forall
  intro n
  change _ ≤ variance ω A (rect (2^n*w) (2^n*w)) - 21/(2*(↑(2^n*w:ℕ)):ℝ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (doubling hm ht hu ha (by positivity))

theorem thin_bound (hc : Clear ω A) (hw : 0 < w) :
    variance ω A (rect (32*w) w) ≤ 28/(32*w:ℝ) := by
  have hi (k : ℕ) (hk : 0 < k) :=
    grow_up hm ht hu ha (show 0 < 32*w by omega) (show 0 < k*w by positivity)
  have hs := square_bound hm ht hu ha hc (show 0 < 32*w by omega)
  have hh (k : ℕ) (hk : 0 < k) :
      variance ω A (rect (32*w) (k*w)) ≤ variance ω A (rect (32*w) ((2*k)*w)) +
        7/(2*(32*w):ℝ) := by
    rw [Nat.mul_assoc]; simpa using hi _ hk
  have h0 := hh 1 (by decide)
  rw [one_mul] at h0
  push_cast at hs
  have he : (28:ℝ)/(32*w) = 21/(2*(32*w)) + 5*(7/(2*(32*w))) := by field_simp;ring
  rw [he]
  linarith only [hs,h0,hh 2 (by decide),hh 4 (by decide),hh 8 (by decide),hh 16 (by decide)]

end Nematic.Velocity
