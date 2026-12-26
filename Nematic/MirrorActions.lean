module

public import Nematic.MirrorSurface

/-!
# Local actions preserve a uniform bound on excitation energy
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

structure Acts (G : ∀ n, Generator (I n) R) (A : Family I) : Prop where
  bound : Bounded A
  contact : Touch G A
  cost : ∀ {X : Family I}, Light X → Energy G X → Energy G (A*X)

theorem Acts.one (G : ∀ n, Generator (I n) R) : Acts G 1 where
  bound := Bounded.one
  contact := ⟨∅,Eventually.of_forall fun _ _ _ _ => Commute.one_left _⟩
  cost _ h := by rwa [one_mul]

theorem Acts.mul (ha : Acts G A) (hb : Acts G B) : Acts G (A*B) where
  bound := ha.bound.mul hb.bound
  contact := ha.contact.mul hb.contact
  cost h k := by rw [mul_assoc]; exact ha.cost (hb.bound.left h) (hb.cost h k)

theorem Acts.add (ha : Acts G A) (h : Surface G) (hb : Acts G B) : Acts G (A+B) where
  bound := ha.bound.add hb.bound
  contact := ha.contact.add hb.contact
  cost u v := by rw [add_mul]; exact (ha.cost u v).add h.good (hb.cost u v)

theorem Acts.scale (ha : Acts G A) (h : Surface G) (t : ℝ) : Acts G (t • A) where
  bound := ha.bound.scale t
  contact := ha.contact.scale t
  cost u v := by rw [smul_mul_assoc]; exact (ha.cost u v).scale h.good t

theorem Acts.right (ha : Acts G A) (h : Light X) (k : Energy G X) :
    Energy G (X * star A) := by simpa using (ha.cost h.adj k.adj).adj

theorem Acts.sand (ha : Acts G A) (hb : Acts G B) (h : Light X) (k : Energy G X) :
    Energy G (fun n => sandwich (A n) (X n) (B n)) :=
  hb.right (ha.bound.left h) (ha.cost h k)

theorem Acts.of_eventuallyEq (ha : Acts G A) (he : ∀ᶠ n in atTop, A n = B n) : Acts G B := by
  constructor
  · obtain ⟨c,hc,hb⟩ := ha.bound
    exact ⟨c,hc,by filter_upwards [he,hb] with n hn kn; rwa [← hn]⟩
  · obtain ⟨s,hc⟩ := ha.contact
    exact ⟨s,by filter_upwards [he,hc] with n hn kn; rwa [← hn]⟩
  · intro X hx hk
    apply Limited.of_le (ha.cost hx hk)
    filter_upwards [he] with n hn
    simp only [Pi.mul_apply,hn,le_refl]

theorem projection (h : Surface G) (ha : Bounded A) (ht : Touch G A)
    (hd : Bounded (deriv G A)) (hp : ∀ᶠ n in atTop, (A n)ᴴ * A n = A n) :
    Acts G A := by
  refine ⟨ha,ht,?_⟩
  intro X hx hk
  obtain ⟨c,hc,he⟩ := shifted h ht ha hd hx (ha.left hx)
  obtain ⟨d,hd,hk⟩ := hk
  refine ⟨d+2*c,by positivity,?_⟩
  filter_upwards [he,hk,hp] with n hn kn pn
  simp only [Pi.mul_apply,← Matrix.mul_assoc,pn] at hn ⊢
  have hh := (h.good n).nn (X n - A n * X n)
  rw [(h.good n).pos.diff] at hh
  linarith only [hh,kn,(abs_le.mp hn).1]

theorem partial_action (h : Surface G) (ha : Bounded A) (ht : Touch G A)
    (hd : Bounded (deriv G A)) (hb : Acts G B)
    (hp : ∀ᶠ n in atTop, (A n)ᴴ * A n = B n) :
    Acts G A := by
  refine ⟨ha,ht,?_⟩
  intro X hx hk
  obtain ⟨c,hc,he⟩ := shifted h ht ha hd hx (ha.left hx)
  obtain ⟨d,hd,hk'⟩ := hb.cost hx hk
  obtain ⟨e,he',hk⟩ := hk
  refine ⟨d+e+c,by positivity,?_⟩
  filter_upwards [he,hk,hk',hp] with n hn kn ln pn
  simp only [Pi.mul_apply,← Matrix.mul_assoc,pn] at hn ln ⊢
  have hh := (h.good n).pos.abs_le (X n) (B n * X n)
  linarith only [(abs_le.mp hn).1,kn,ln,(abs_le.mp hh).2]

end Nematic.RP
