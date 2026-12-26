module

public import Nematic.MirrorSpin

/-!
# Successive columns of the square half-plane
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

variable {T : Family I → Prop} {E F : Ind → Family I}

def UnitFamily (E : Ind → Family I) := ∀ᶠ n in atTop, MatrixBasis (fun i => E i n)

def Separate (E F : Ind → Family I) :=
  ∀ᶠ n in atTop, ∀ i j, Commute (E i n) (F j n)

def Full (T : Family I → Prop) (X : Family I) (E : Ind → Family I) :=
  ∀ i, Mult T X (E i)

theorem all_units (h : UnitFamily E)
    (he : ∀ p q : C, p ≠ q → Mult T X (E (p,q) + E (q,p))) : Full T X E := by
  have hx (p q : C) (hp : p ≠ q) : Mult T X (E (p,q)) := by
    have ht : ∃ r : C, p ≠ r ∧ q ≠ r := by
      clear hp; revert q; revert p; decide
    obtain ⟨r,hp',hq'⟩ := ht
    exact ((he p r hp').mul (he r q (Ne.symm hq'))).eq (h.mono fun _ hn =>
      hn.symmetric hp' hq' hp)
  rintro ⟨p,q⟩
  by_cases ho : p = q
  · subst q
    have ha : p ≠ p+1 := by exact (by decide : ∀ i : C, i ≠ i+1) p
    exact ((hx _ _ ha).mul (hx _ _ (Ne.symm ha))).eq (h.mono fun n hn => by
      simpa only [Pi.mul_apply,ite_true] using hn.mul p (p+1) (p+1) p)
  exact hx _ _ ho

theorem link_eval (E F : Ind → Family I) (u : ℝ) (n : ℕ) :
    link u E F n = link u (fun i => E i n) (fun i => F i n) := by
  simp only [link,channel,Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply]

theorem Full.linked (he : Full T X E) (hx : Near G X) (hf : Full T X F) (u : ℝ) :
    Mult T X (link u E F) :=
  Mult.sum hx _ fun a _ => (he a).mul (((hf a).scale hx (1-u)).add hx
    ((hf a.swap).scale hx u))

theorem next_site (hx : Near G X) (he : Full T X E)
    (h : UnitFamily E) (k : UnitFamily F) (hc : Separate E F) (u : ℝ)
    (hd : ∀ a, Mult T X (link u E F * E a - E a * link u E F)) : Full T X F := by
  have ht (p q : C) (hp : p ≠ q) : Mult T X (channel u F (p,q)) := by
    refine (Mult.sum hx Finset.univ fun i : C => fun _ =>
      ((he (i,p)).mul (hd (q,q))).mul (he (q,i))).eq ?_
    filter_upwards [h,hc] with n hn kn
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.sub_apply,link_eval]
    exact hn.isolate kn u hp
  apply all_units k
  intro p q hp
  rw [← channel_pair u]
  exact (ht p q hp).add hx (ht q p (Ne.symm hp))

abbrev Plane (I : ℕ → Type) := Cell → Ind → Family I

def innerLinks (u : ℝ) (D : Plane I) (x : Cell) :=
  link u (D x) (D (x-step false)) + link u (D x) (D (x+step true)) +
    link u (D x) (D (x-step true))

def incidentLinks (u : ℝ) (D : Plane I) (x : Cell) :=
  link u (D x) (D (x+step false)) + innerLinks u D x

structure Square (G : ∀ n, Generator (I n) R) (u : ℝ) (D : Plane I) : Prop where
  basis : ∀ x : Cell, 0 ≤ x.1 → UnitFamily (D x)
  zero : ∀ x : Cell, x.1 < 0 → ∀ i, ∀ᶠ n in atTop, D x i n = 0
  dis : ∀ x : Cell, 0 ≤ x.1 → Separate (D x) (D (x+step false))
  touch : ∀ x i, Touch G (D x i)
  bounded : ∀ x i, Bounded (D x i)
  adj : ∀ x i, ∀ᶠ n in atTop, (D x i n)ᴴ = D x i.swap n
  first : ∀ x : Cell, x.1 = 0 → ∀ i, Crossing G (D x i + D x i.swap)
  edge : ∀ x : Cell, 0 ≤ x.1 → ∀ i, ∀ᶠ n in atTop, deriv G (D x i) n =
    (incidentLinks u D x * D x i - D x i * incidentLinks u D x) n

end Nematic.RP
