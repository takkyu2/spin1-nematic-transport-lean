module

public import Nematic.BeamPay

/-!
# Contracting a complete family of directed commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Beam

open Radix Diagram Batch Finset


variable {w b p d k a : ℕ} {ω : State} {v : ℕ → ℝ}

abbrev Pairs (d : ℕ) := List (Ticket (2^d) × Ticket (2^d))

def income (ω : State) (u : Sample (2^d)) (t : Bool) (i : Fin (2^d)) (z : Span (2^d)) :=
  z.pay i (Stencil.force ω (u.onGrid i) t)

def entry (w b p k a : ℕ) (u : Sample (2^d)) (t : Bool) (c : ℤ)
    (z : Span (2^d)) (l r : Ticket (2^d)) :=
  (z.bill w b p k a u t false l c).link w (z.bill w b p k a u t true r (-c))

def entered (p b k : ℕ) (u : Sample (2^d)) (t : Bool) (z : Span (2^d))
    (l r : Ticket (2^d)) :=
  z.posted p b k u t false l && z.posted p b k u t true r

theorem entry_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hp : 0<p) (hb : p+9 ≤ b) (hw : b+16*(k+1) ≤ w)
    {u : Sample (2^d)} (hu : 2*(u.word.length+1) < 32768) (t : Bool)
    {z : Span (2^d)} {l r : Ticket (2^d)}
    (h : entered p b k u t z l r = true) {c : ℤ} (hc : |c| ≤ 256) :
    (entry w b p k a u t c z l r).cost w b v =
    ∑ i : Fin (2^d), ((c:ℝ) * signed p a i) * income ω u t i z := by
  rw [entered,Bool.and_eq_true] at h
  rw [entry,Panel.link_cost,Span.bill_eq ht hs hv hp hb hw t false h.1 hc,
    Span.bill_eq ht hs hv hp hb hw t true h.2 (by simpa using hc),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hz : z.keep.atRow i
  · simp only [hz,ite_true,more_eq i _ _ _ _ hu,income,Span.pay,Stencil.force,
      Bool.false_eq_true,ite_false,Int.cast_neg]
    ring
  · simp [hz,income,Span.pay]

def valid (p b k : ℕ) (u : Sample (2^d)) (t : Bool) :
    List (Span (2^d)) → Pairs d → Bool
  | [], [] => true
  | z::zs, (l,r)::ts => entered p b k u t z l r && valid p b k u t zs ts
  | _,_ => false

def runDeck (w b p k a : ℕ) (u : Sample (2^d)) (t : Bool) (c : ℤ) :
    List (Span (2^d)) → Pairs d → Panel
  | z::zs, (l,r)::ts => (entry w b p k a u t c z l r).link w (runDeck w b p k a u t c zs ts)
  | _,_ => ⟨0,0⟩

theorem deck_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hp : 0<p) (hb : p+9 ≤ b) (hw : b+16*(k+1) ≤ w)
    {u : Sample (2^d)} (hu : 2*(u.word.length+1) < 32768) (t : Bool)
    {zs : List (Span (2^d))} {ts : Pairs d}
    (h : valid p b k u t zs ts = true) {c : ℤ} (hc : |c| ≤ 256) :
    (runDeck w b p k a u t c zs ts).cost w b v =
    ∑ i : Fin (2^d), ((c:ℝ) * signed p a i) * (zs.map (income ω u t i)).sum := by
  induction zs generalizing ts with
  | nil => cases ts <;> simp [runDeck,Panel.cost]
  | cons z zs ih =>
    cases ts with
    | nil => contradiction
    | cons lr ts =>
      obtain ⟨l,r⟩ := lr
      rw [valid,Bool.and_eq_true] at h
      rw [runDeck,Panel.link_cost,entry_eq ht hs hv hp hb hw hu t h.1 hc,ih h.2]
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]

structure Deck (d : ℕ) where
  column : ℕ
  probe : Sample (2^d)
  receipts : Bool → Pairs d

def Deck.ok (p b k : ℕ) (D : Deck d) :=
  decide (2*(D.probe.word.length+1)<32768) &&
  (D.probe.ok.both (every easy D.probe.homes)).test &&
  valid p b k D.probe false D.probe.ports (D.receipts false) &&
  valid p b k D.probe true D.probe.ports (D.receipts true)

def Deck.side (w b p k : ℕ) (t : Bool) (c : ℤ) (D : Deck d) :=
  runDeck w b p k D.column D.probe t c D.probe.ports (D.receipts t)

def Deck.rate (p : ℕ) (ω : State) (t : Bool) (D : Deck d) :=
  ∑ i : Fin (2^d), (signed p D.column i:ℝ) *
    Stencil.totalForce ω (cells i D.probe.homes) (D.probe.onGrid i) t

theorem Deck.side_eq (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hp : 0<p) (hb : p+9 ≤ b) (hw : b+16*(k+1) ≤ w)
    {D : Deck d} (h : D.ok p b k = true) (t : Bool) {c : ℤ} (hc : |c| ≤ 256) :
    (D.side w b p k t c).cost w b v = c * D.rate p ω t := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at h
  have hz : valid p b k D.probe t D.probe.ports (D.receipts t) = true := by
    cases t
    · exact h.1.2
    · exact h.2
  rw [side,deck_eq ht hs hv hp hb hw h.1.1.1 _ hz hc,rate,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨ho,he⟩ := (Flag.at_both i _ _).mp (Flag.of_test i _ h.1.1.2)
  rw [mul_assoc,show income ω D.probe t i = Span.pay i (Stencil.force ω (D.probe.onGrid i) t) from rfl,
    ports_eq i D.probe ho he,Stencil.totalForce]

def Deck.drift (p : ℕ) (ω : State) (D : Deck d) :=
  D.rate p ω false - D.rate p ω true

theorem Deck.station {J : ℝ} (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    {D : Deck d} (hz : D.ok p b k = true) :
    D.rate p ω false + D.rate p ω true = (1+2*J) * D.drift p ω := by
  simp only [ok,Bool.and_eq_true] at hz
  unfold drift rate
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have ho := ((Flag.at_both i _ _).mp (Flag.of_test i _ hz.1.1.2)).1
  have he := Stencil.force_eq h ht hu (support i _ ho)
  linear_combination -2*(signed p D.column i:ℝ) * he

def Deck.pay (w b p k : ℕ) (s q : ℤ) (D : Deck d) :=
  (D.side w b p k false (q-s)).link w (D.side w b p k true (-(q+s)))

theorem Deck.pay_eq {J : ℝ} (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    (hp : 0<p) (hb : p+9 ≤ b) (hw : b+16*(k+1) ≤ w)
    {D : Deck d} (hz : D.ok p b k = true) {s q : ℤ}
    (hl : |q-s| ≤ 256) (hr : |-(q+s)| ≤ 256) :
    (D.pay w b p k s q).cost w b v = ((q:ℝ)-s*(1+2*J)) * D.drift p ω := by
  rw [pay,Panel.link_cost,side_eq h.1 hs hv hp hb hw hz false hl,
    side_eq h.1 hs hv hp hb hw hz true hr]
  push_cast
  have he := station h ht hu hz
  unfold drift at *
  linear_combination -(s:ℝ) * he

end Nematic.Beam
