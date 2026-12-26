module

public import Nematic.RadixSelect

/-!
# Simultaneous transpositions of disjoint pairs of lanes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Radix

open Finset

variable {w n i d x : ℕ}

@[simp] theorem limb_zero (w i : ℕ) : limb w 0 i = 0 := by
  simp [limb_eq]

theorem limb_right (w x i d : ℕ) :
    limb w (x >>> (w*d)) i = limb w x (i+d) := by
  rw [limb,limb,← Nat.shiftRight_add,add_comm (w*d),← mul_add]

theorem bit_limb {j : ℕ} (hj : j < w) (x i : ℕ) :
    (limb w x i).testBit j = x.testBit (w*i+j) := by
  rw [limb_eq,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,← pow_mul,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem limb_left (w x i d : ℕ) :
    limb w (x <<< (w*d)) i = if d ≤ i then limb w x (i-d) else 0 := by
  split
  next h =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [limb_eq,Nat.shiftLeft_eq,pow_mul,pow_add,mul_comm x,
      Nat.mul_div_mul_left _ _ (by positivity),Nat.add_sub_cancel_left,limb_eq]
  next h =>
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < w
    · have hh := Nat.mul_le_mul_left w (show i+1 ≤ d by omega)
      rw [mul_add,mul_one] at hh
      rw [bit_limb hj,Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬w*i+j ≥ w*d)]
      simp
    simp [limb_eq,Nat.testBit_mod_two_pow,hj]

theorem limb_trim (w n x i : ℕ) :
    limb w (trim w n x) i = if i < n then limb w x i else 0 := by
  split
  next h => exact limb_mod h _ _
  next h =>
    have hs : (2^w:ℕ)^n ≤ (2^w)^i := Nat.pow_le_pow_right (by positivity) (by omega)
    rw [trim_eq,limb_eq,Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le hs)]
    simp

/-- The bottom bit of each control word is broadcast across the whole limb. -/
def flags (w n r : ℕ) := ones w * extract w n r 0 1

theorem flags_spec (hw : 0 < w) (hi : i < n) (r : ℕ) :
    limb w (flags w n r) i =
      if limb w r i % 2 = 1 then ones w else 0 := by
  have h (j : ℕ) (hj : j < n) : limb w (extract w n r 0 1) j = limb w r j % 2 := by
    simpa using slice hj hw (by omega : 0+1 ≤ w) r
  have hg (j : ℕ) (hj : j < n) : ones w * limb w (extract w n r 0 1) j < 2^w := by
    rw [h j hj]
    exact (Nat.mul_le_mul_left _ (by omega : limb w r j % 2 ≤ 1)).trans_lt
      (by rw [mul_one]; exact ones_lt le_rfl)
  rw [flags,limb_mul hg hi,h i hi]
  split
  next h => rw [h,mul_one]
  next h => rw [show limb w r i % 2 = 0 by omega,mul_zero]

/-- If both ends request the next swap, the second request is suppressed. -/
def marked (w n d r : ℕ) (i : ℕ) : Bool :=
  decide (i+d < n) && (limb w r i % 2 == 1)

def active (w n d r : ℕ) (i : ℕ) : Bool :=
  marked w n d r i && !(decide (d ≤ i) && marked w n d r (i-d))

def moves (w n d r : ℕ) :=
  let m := trim w (n-d) (flags w n r)
  m ^^^ (m &&& (m <<< (w*d)))

theorem mark_eq (hw : 0 < w) (n d r i : ℕ) :
    limb w (trim w (n-d) (flags w n r)) i = if marked w n d r i then ones w else 0 := by
  rw [limb_trim,marked]
  by_cases hi : i < n-d
  · rw [ite_eq_left hi,flags_spec hw (by omega : i < n),decide_eq_true (by omega : i+d < n)]
    simp
  rw [ite_eq_right hi,decide_eq_false (by omega : ¬i+d < n)]
  rfl

theorem moves_eq (hw : 0 < w) (n d r i : ℕ) :
    limb w (moves w n d r) i = if active w n d r i then ones w else 0 := by
  simp only [moves,limb_xor,limb_and,limb_left,mark_eq hw,active]
  by_cases hh : d ≤ i <;> by_cases h : marked w n d r i <;> by_cases g : marked w n d r (i-d) <;>
    simp [hh,h,g]

def partner (w n d r i : ℕ) :=
  if active w n d r i then i+d
  else if d ≤ i ∧ active w n d r (i-d) then i-d else i

theorem partner_spec (hi : i < n) (w d r : ℕ) :
    partner w n d r i < n ∧ partner w n d r (partner w n d r i) = i := by
  have ht (a : ℕ) (h : active w n d r a) : a+d < n ∧ ¬active w n d r (a+d) := by
    simp only [active,marked,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
      Bool.not_eq_true'] at h ⊢
    simp [h.1.1,h.1.2]
  conv => lhs; rw [partner]
  by_cases hh : active w n d r i
  · have e := ht i hh
    simp [partner,hh,e.1,e.2]
  by_cases hz : d ≤ i ∧ active w n d r (i-d)
  · have he := hz.2
    simp [partner,hh,hz.1,he,Nat.sub_add_cancel hz.1]
    omega
  simp [partner,hh,hz,hi]

def swap (w n d r x : ℕ) :=
  let m := moves w n d r
  select m (x >>> (w*d)) (select (m <<< (w*d)) (x <<< (w*d)) x)

theorem swap_eq (hw : 0 < w) (n d r x i : ℕ) :
    limb w (swap w n d r x) i = limb w x (partner w n d r i) := by
  unfold swap partner
  split
  next h =>
    rw [when_set (by rw [moves_eq hw,ite_eq_left h] : limb w (moves w n d r) i = ones w),limb_right]
  next h =>
    rw [when_clear (by rw [moves_eq hw,ite_eq_right h] : limb w (moves w n d r) i = 0)]
    split
    next g =>
      rw [when_set (by rw [limb_left,ite_eq_left g.1,moves_eq hw,ite_eq_left g.2] :
        limb w (moves w n d r <<< (w*d)) i = ones w),limb_left,ite_eq_left g.1]
    next g =>
      refine when_clear ?_ _ _
      rw [limb_left]
      split
      next h' => rw [moves_eq hw,ite_eq_right (fun h'' => g ⟨h',h''⟩)]
      rfl

theorem swap_sum {M : Type} [AddCommMonoid M] (hw : 0 < w) (n d r x : ℕ) (f : ℕ → M) :
    ∑ i ∈ range n, f (limb w (swap w n d r x) i) =
      ∑ i ∈ range n, f (limb w x i) := by
  have h (i : ℕ) (hi : i ∈ range n) := partner_spec (mem_range.mp hi) w d r
  exact sum_nbij' (partner w n d r) (partner w n d r)
    (fun _ hi => mem_range.mpr (h _ hi).1) (fun _ hi => mem_range.mpr (h _ hi).1)
    (fun _ hi => (h _ hi).2) (fun _ hi => (h _ hi).2)
    (fun i _ => congrArg f (swap_eq hw _ _ _ _ i))

end Nematic.Radix
