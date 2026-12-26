module

public import Nematic.BeamBonds

/-!
# One masked, signed batch of microscopic force terms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset


variable {w b p d n k a : ℕ} {ω : State} {v : ℕ → ℝ}

def expand (w d p a : ℕ) :=
  widen d p w a + splash w (2^d) (1 <<< (p-1))

theorem expand_spec (hp : 0<p) (hw : p+1 ≤ w) :
    Stores w (p+1) (2^d) (expand w d p a) (signed p a) := by
  have ht : (2:ℕ)^(p-1) < 2^p := Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : (2:ℕ)^(p-1) < 2^w := ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hb (i) (hi : i<2^d) :
      limb w (widen d p w a) i + limb w (splash w (2^d) (2^(p-1))) i < 2^w := by
    rw [widen_eq (by omega) (by omega) hi,limb_splash (by omega) hh hi]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hw)
    rw [pow_succ,mul_two]
    exact Nat.add_lt_add (Radix.lt ..) ht
  intro j hj
  have hu : (limb p a j:ℤ) < 2^p := by exact_mod_cast (Radix.lt p a j)
  have ha : (2:ℤ)^p = 2^(p-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
  have hq : 0 < (2:ℤ)^(p-1) := by positivity
  rw [expand,Nat.shiftLeft_eq,one_mul,limb_add hb hj,widen_eq (by omega) (by omega) hj,
    limb_splash (by omega) hh hj,signed,Nat.add_sub_cancel,abs_lt]
  push_cast
  omega

def Span.coeff (w d p a : ℕ) (c : ℤ) (z : Span (2^d)) :=
  let y := resize w (p+1) (p+9) (2^d) c (expand w d p a)
  Batch.choose w d z.keep y (splash w (2^d) (1 <<< (p+8)))

theorem coeff_spec (hp : 0<p) (hw : p+9 ≤ w) (ht : 16 ≤ w)
    {c : ℤ} (hc : |c| ≤ 256) (z : Span (2^d)) :
    Stores w (p+9) (2^d) (z.coeff w d p a c)
    (fun j => if h : j<2^d then if z.keep.atRow ⟨j,h⟩ then c*signed p a j else 0 else 0) := by
  have h := (expand_spec (d:=d) (a:=a) hp (by omega : p+1 ≤ w)).resize
    (by omega) (by omega) hw (c:=c) (by simpa using hc)
  have hy : Stores w (p+9) (2^d) (splash w (2^d) (1 <<< (p+8))) (fun _ => 0) := by
    intro i hi
    rw [Nat.shiftLeft_eq,one_mul,limb_splash (by omega)
      (Nat.pow_lt_pow_right (by decide) (show p+8<w by omega)) hi]
    simp
  exact Stores.choose z.keep ht h hy

def Span.more (u : Sample n) (t r : Bool) (z : Span n) : List (Bar n) :=
  let e := Bar.mk (if t then Flag.yes n else Flag.no n) z.x z.y
  if r then u.word ++ [e] else e::u.word

def Span.unit (u : Sample n) (t r : Bool) (z : Span n) := strip (z.more u t r)

theorem more_eq (i : Fin n) (u : Sample n) (t r : Bool) (z : Span n)
    (h : 2*(u.word.length+1) < 32768) :
    expect ω ((z.unit u t r).atRow i) =
      let e : Stencil.Link Cell := (t,pos i z.x,pos i z.y)
      let word := if r then u.onGrid i ++ [e] else e::u.onGrid i
      (Stencil.read ω word).re := by
  have h' : 2*(z.more u t r).length < 32768 := by
    cases r <;> simpa [Span.more] using h
  rw [Span.unit,strip_eq _ _ h',draw_eq]
  cases r <;> cases t <;>
    simp [Span.more,Sample.onGrid,Stencil.rename,Stencil.onSite,Bar.link,pos]

def Span.posted (p b k : ℕ) (u : Sample (2^d)) (t r : Bool)
    (z : Span (2^d)) (ticket : Ticket (2^d)) :=
  ready b (p+9) k (z.unit u t r) ticket

def Span.bill (w b p k a : ℕ) (u : Sample (2^d)) (t r : Bool)
    (z : Span (2^d)) (ticket : Ticket (2^d)) (c : ℤ) :=
  Panel.wrap d (applyRows w b (p+9) k (z.coeff w d p a c) (z.unit u t r) ticket)

theorem Span.bill_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hp : 0<p) (hb : p+9 ≤ b) (hw : b+16*(k+1) ≤ w)
    {u : Sample (2^d)} (t r : Bool) {z : Span (2^d)} {ticket : Ticket (2^d)}
    (h : z.posted p b k u t r ticket = true) {c : ℤ} (hc : |c| ≤ 256) :
    (z.bill w b p k a u t r ticket c).cost w b v =
      ∑ i : Fin (2^d), if z.keep.atRow i then
        ((c:ℝ)*signed p a i) * expect ω ((z.unit u t r).atRow i) else 0 := by
  rw [bill,Panel.cost_wrap,applyRows_eq ht hs hv (coeff_spec hp (by omega) (by omega) hc z)
    (by omega) hw _ _ h,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [dite_eq_left i.isLt]
  split <;> simp

end Nematic.Beam
