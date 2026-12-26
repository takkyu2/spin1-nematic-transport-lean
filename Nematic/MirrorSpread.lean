module

public import Nematic.MirrorColumn

/-!
# The internal generator spreads null multipliers to the entire half-plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {R : Type}
  {G : ∀ n, Generator (I n) R} {A B X Y : Family I}

variable {u : ℝ} {D : Plane I} {S : Family I}

def atoms (D : Plane I) (S : Family I) (A : Family I) :=
  A = S ∨ ∃ x i, A = D x i

theorem letter (D : Plane I) (S : Family I) (x : Cell) (i : Ind) :
    LocalPoly (atoms D S) (D x i) := .atom (Or.inr ⟨x,i,rfl⟩)

theorem link_local (D : Plane I) (S : Family I) (u : ℝ) (x y : Cell) :
    LocalPoly (atoms D S) (link u (D x) (D y)) :=
  LocalPoly.sum _ fun a _ => (letter D S x a).mul
    (((letter D S y a).scale (1-u)).add ((letter D S y a.swap).scale u))

theorem link_bounded (h : Square G u D) (x y : Cell) :
    Bounded (link u (D x) (D y)) := by
  have he (i) := (h.bounded x i).mul
    (((h.bounded y i).scale (1-u)).add ((h.bounded y i.swap).scale u))
  unfold link channel
  generalize (Finset.univ : Finset Ind) = s
  induction s using Finset.induction_on with
  | empty => simp; simpa using (Bounded.one (I:=I)).scale 0
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (he i).add ih

theorem Bounded.of_eventuallyEq (h : Bounded A) (he : ∀ᶠ n in atTop, A n = B n) :
    Bounded B := by
  obtain ⟨c,hc,hb⟩ := h
  exact ⟨c,hc,by filter_upwards [he,hb] with n hn kn; rwa [← hn]⟩

theorem Square.deriv_bound (h : Square G u D) (x : Cell) (hx : 0 ≤ x.1) (i : Ind) :
    Bounded (deriv G (D x i)) := by
  have hd : Bounded (incidentLinks u D x) := (link_bounded h _ _).add
    (((link_bounded h _ _).add (link_bounded h _ _)).add (link_bounded h _ _))
  exact ((hd.mul (h.bounded x i)).sub ((h.bounded x i).mul hd)).of_eventuallyEq
    ((h.edge x hx i).mono fun _ e => e.symm)

theorem Square.acts (h : Square G u D) (hg : Surface G) (x : Cell) (i : Ind) :
    Acts G (D x i) := by
  by_cases hx : 0 ≤ x.1
  · have he (p q : C) : ∀ᶠ n in atTop, (D x (p,q) n)ᴴ * D x (p,q) n = D x (q,q) n := by
      filter_upwards [h.basis x hx,h.adj x (p,q)] with n hn kn
      rw [kn]
      simpa only [ite_true,Prod.swap_prod_mk] using hn.mul q p p q
    exact partial_action hg (h.bounded _ _) (h.touch _ _) (h.deriv_bound _ hx _)
      (projection hg (h.bounded _ _) (h.touch _ _) (h.deriv_bound _ hx _) (he i.2 i.2))
      (he i.1 i.2)
  exact ((Acts.one G).scale hg 0).of_eventuallyEq
    ((h.zero x (lt_of_not_ge hx) i).mono fun _ he => by simp [he])

structure Marker (G : ∀ n, Generator (I n) R) (S : Family I) : Prop where
  self : star S = S
  unit : star S * S = 1
  bound : Bounded S
  touch : Touch G S
  const : deriv G S = 0

theorem Square.core (h : Square G u D) (hg : Surface G) (hs : Marker G S) :
    Core G (atoms D S) := by
  refine ⟨hg,?_,?_,?_⟩
  · rintro _ (rfl|⟨x,i,rfl⟩)
    · exact partial_action hg hs.bound hs.touch (by rw [hs.const]; simpa using (Bounded.one (I:=I)).scale 0) (Acts.one G)
        (Eventually.of_forall fun n => congrFun hs.unit n)
    exact h.acts hg _ _
  · rintro _ (rfl|⟨x,i,rfl⟩)
    · rw [hs.self]; exact .atom (Or.inl rfl)
    exact (letter _ _ x i.swap).eq ((h.adj x i).mono fun _ he => he.symm)
  · rintro _ (rfl|⟨x,i,rfl⟩)
    · rw [hs.const]; exact .zero
    by_cases hx : 0 ≤ x.1
    · have ha : LocalPoly (atoms D S) (incidentLinks u D x) :=
        (link_local _ _ _ _ _).add
          (((link_local _ _ _ _ _).add (link_local _ _ _ _ _)).add (link_local _ _ _ _ _))
      exact ((ha.mul (letter _ _ x i)).sub ((letter _ _ x i).mul ha)).eq
        ((h.edge x hx i).mono fun _ he => he.symm)
    exact LocalPoly.zero.eq ((h.zero x (lt_of_not_ge hx) i).mono fun _ he =>
      by simp [deriv,bracket,he])

theorem Square.full (h : Square G u D) (hx : Near G X) (hs : Marker G S) (x : Cell) :
    Full (atoms D S) X (D x) := by
  have hc := h.core hx.toSurface hs
  have hb (x : Cell) (he : x.1 ≤ 0) : Full (atoms D S) X (D x) := by
    rcases he.eq_or_lt with he|he
    · exact all_units (h.basis x he.ge) fun p q _ =>
        Mult.cross ((letter _ _ x (p,q)).add (letter _ _ x (q,p))) hx hc (h.first x he (p,q))
    intro i
    exact ((Mult.one X).scale hx 0).eq ((h.zero x he i).mono fun _ hn => by simp [hn])
  suffices ∀ n : ℕ, ∀ x : Cell, x.1 ≤ n → Full (atoms D S) X (D x) from
    this x.1.toNat _ (by omega)
  intro n
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    intro y hy
    by_cases hh : y.1 ≤ n
    · exact ih _ hh
    let z := y-step false
    have hz : z.1 = n := by simp [z,step]; omega
    have ht : z + step false = y := sub_add_cancel ..
    have hj := ih z hz.le
    have hm : Mult (atoms D S) X (innerLinks u D z) := by
      have ha := hj.linked hx (ih (z-step false) (by simp [step,hz])) u
      have hb := hj.linked hx (ih (z+step true) (by simp [step,hz])) u
      have hc := hj.linked hx (ih (z-step true) (by simp [step,hz])) u
      exact (ha.add hx hb).add hx hc
    have hn : 0 ≤ z.1 := by omega
    rw [← ht]
    refine next_site hx hj (h.basis z hn) (h.basis _ (by simp [step]; omega))
      (h.dis z hn) u ?_
    intro a
    refine (((hj a).delta hx hc).sub hx ((hm.mul (hj a)).sub hx ((hj a).mul hm))).eq ?_
    filter_upwards [h.edge z hn a] with k hk
    simp only [Pi.sub_apply,hk,incidentLinks,Pi.mul_apply,Pi.add_apply,add_mul,mul_add]
    abel

end Nematic.RP
