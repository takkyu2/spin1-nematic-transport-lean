module

public import Nematic.BatchWeight
public import Nematic.BatchKey

/-!
# Posting the reduced diagrams with their signed coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

open Finset

variable {w p b d k x : ℕ} {f : ℕ → ℤ} {ω : State}

def boost (w d : ℕ) : ℕ → ℕ → List (Flag (2^d)) → ℕ
  | _, a, [] => a
  | p, a, y::ys =>
    let z := choose w d y (resize w p (p+2) (2^d) 3 a) (resize w p (p+2) (2^d) 1 a)
    boost w d (p+2) z ys

def charged (f : ℕ → ℤ) (l : List (Flag (2^d))) (i : ℕ) :=
  if h : i < 2^d then (factors ⟨i,h⟩ l:ℤ) * f i else 0

theorem Stores.congr (h : Stores w p (2^d) x f) {g : ℕ → ℤ} (hs : ∀ i < 2^d, f i = g i) :
    Stores w p (2^d) x g := by
  intro i hi
  rw [← hs i hi]
  exact h i hi

theorem Stores.boost (h : Stores w p (2^d) x f) (hp : 0 < p) (hw : 16 ≤ w)
    (l : List (Flag (2^d))) (hb : p+2*l.length ≤ w) :
    Stores w (p+2*l.length) (2^d) (boost w d p x l) (charged f l) := by
  induction l generalizing p x f with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero,Batch.boost]
    exact h.congr fun j hj => by simp [charged,factors,hj]
  | cons a t ih =>
    rw [List.length_cons] at hb ⊢
    have ho : p+2 ≤ w := by omega
    have hi : (p+2)-p = 2 := by omega
    have ha := h.resize hp (Nat.le_add_right p 2) ho (c:=3) (by rw [hi]; decide)
    have ht := h.resize hp (Nat.le_add_right p 2) ho (c:=1) (by rw [hi]; decide)
    have hg := ih (ha.choose a hw ht) (by omega) (by omega)
    rw [Batch.boost,show p+2*(t.length+1)=p+2+2*t.length by omega]
    refine hg.congr fun i h => ?_
    simp [charged,h,factors,mul_left_comm,mul_assoc]

def post (_w b : ℕ) (x y : ℕ) := x + (1 <<< b)*y

theorem post_eq (h : Stores w b (2^d) x f) (hb : 0 < b) (hw : b ≤ w)
    {y : ℕ} (hy : ∀ i : Fin (2^d), limb w y i < 2^(w-b)) (v : ℕ → ℝ) :
    tally w b d (post w b x y) v = ∑ j ∈ range (2^d), (f j:ℝ) * v (limb w y j) := by
  have ha : (2:ℕ)^b * 2^(w-b) = 2^w := by rw [← pow_add,Nat.add_sub_of_le hw]
  have ht (j) (hj : j<2^d) : 2^b * limb w y j < 2^w := by
    exact (Nat.mul_lt_mul_of_pos_left (hy ⟨j,hj⟩) (by positivity : 0 < (2:ℕ)^b)).trans_eq ha
  have hs (j) (hj : j<2^d) : limb w x j + limb w (2^b*y) j < 2^w := by
    rw [limb_mul ht hj]
    have hg := h.narrow hb j hj
    have hm : limb w y j+1 ≤ 2^(w-b) := hy ⟨j,hj⟩
    have he := (Nat.mul_le_mul_left (2^b) hm).trans_eq ha
    rw [Nat.mul_succ] at he
    omega
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  obtain ⟨hl,hr⟩ := address (h.narrow hb i hi) (limb w y i)
  have hu : (limb w x i:ℝ) = f i + 2^(b-1) := by exact_mod_cast (h i hi).2
  rw [post,Nat.shiftLeft_eq,one_mul,limb_add hs hi,limb_mul ht hi,hl,hr,hu,add_sub_cancel_right]

def applyRows (w b p k x : ℕ) (u : Input (2^d)) (r : Ticket (2^d)) :=
  let z := process u r
  let q := p+2*z.loops.length
  let a := resize w q b (2^d) 1 (boost w d p x z.loops)
  post w b a (key w k r.p.keep z.word)

def ready (b p k : ℕ) (u : Input (2^d)) (r : Ticket (2^d)) :=
  let z := process u r
  decide (p+2*z.loops.length ≤ b) && (z.ok.both (accepted k z.word)).test

theorem applyRows_eq (ht : TI ω) (hs : PointGroup.Symmetric ω)
    {v : ℕ → ℝ} (hv : Reads ω k v)
    (h : Stores w p (2^d) x f) (hp : 0 < p) (hw : b+16*(k+1) ≤ w)
    (u : Input (2^d)) (r : Ticket (2^d)) (hr : ready b p k u r = true) :
    tally w b d (applyRows w b p k x u r) v =
      ∑ i ∈ range (2^d), if hi : i < 2^d then (f i:ℝ) * Diagram.expect ω (u.atRow ⟨i,hi⟩) else 0 := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  let z := process u r
  have hw' : 16*(k+1) ≤ w := by omega
  have hy (i : Fin (2^d)) : limb w (key w k r.p.keep z.word) i < 2^(w-b) :=
    (key_lt i z.word r.p.keep hw').trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := h.boost hp (by omega) z.loops (hr.1.trans (by omega))
  have hc := hu.resize (by omega) hr.1 (by omega) (c:=1) (by
    rw [abs_one]; exact one_le_pow₀ (by decide))
  rw [applyRows,post_eq hc (by omega) (by omega) hy]
  refine sum_congr rfl fun j hj => ?_
  replace hj := mem_range.mp hj
  let i : Fin (2^d) := ⟨j,hj⟩
  obtain ⟨hz,ha⟩ := (Flag.at_both i _ _).mp (Flag.of_test i _ hr.2)
  have hl := Reads.key i z.word hv r.p.keep hw' ha
  have he := process_eq i ht hs u r hz
  dsimp only [i,z] at hl he
  simp only [z,dite_eq_left hj,one_mul,charged,hl,he,Int.cast_mul,Int.cast_natCast]
  ring

end Nematic.Batch
