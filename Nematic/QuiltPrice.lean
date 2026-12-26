module

public import Nematic.QuiltCoupler
public import Nematic.QuiltLimit

/-!
# Integer evaluation of the eight edges with one common denominator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

namespace Band
variable {D : Type} [Fintype D] {A : Band D}

variable {G : Gate} {U : Channel Leg}

def pull (G : Gate) (p : Mark) (x y : Slot) :=
  G.bill p (Strip.join x.1 y.1) (Strip.join x.2 y.2)

def inner (A : Band D) (G : Gate) (j : Phase) (s t : Ind) : ℤ :=
  ∑ x, ∑ y, pull G (second (which j) (which (j+1)) s t) x y *
    (A.endpt true x * A.endpt false y)

def bridge (A : Band D) (G : Gate) (s t : Ind) : ℤ :=
  ∑ x, ∑ y, ∑ z, ∑ w, pull G (first (.inr true) s) x y *
    pull G (first (.inl true) t) z w * (A.endpt true x * A.center y z * A.endpt false w)

def along (A : Band D) (G : Gate) (j : Phase) (s t : Ind) : ℤ :=
  ∑ x, ∑ y, ∑ z, ∑ w, pull G (first (which j) s) x y *
    pull G (first (which j) t) z w * (A.run true x z * A.run false y w)

def weight (A : Band D) (G : Gate) : ℤ := G.N*G.N*(A.den*A.den*A.den)

def price (A : Band D) (G : Gate) (j : Phase) (a : Bool) (s t : Ind) : ℤ :=
  if a then
    if j=3 then A.bridge G s t else A.inner G j s t * (G.N*A.den)
  else A.along G j s t * A.den

namespace Exact
variable (h : A.Exact) (hu : G.Lift U)
include hu

theorem pre (p : Mark) (B : Op Leg) (hp : Encodes p B) (x y : Slot) :
    entry (U.apply B) x y = (pull G p x y:ℂ) / G.N := hu p B hp _ _

theorem vertical (j : Phase) (s t : Ind) :
    h.source.view.joined U (which j) (which (j+1)) s t =
      (A.inner G j s t:ℂ) / (G.N*(A.den*A.den):ℂ) := by
  simp only [View.joined,Source.view,inner,pre hu _ _ (second_ok _ _ _ _),
    ← show edgeWord true = upstream from rfl,← show edgeWord false = downstream from rfl,
    h.edge1,Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm]

theorem central (s t : Ind) :
    h.source.view.bridge U s t = (A.bridge G s t:ℂ) / (A.weight G:ℂ) := by
  simp only [View.bridge,Source.view,bridge,Band.weight,pre hu _ _ (first_ok _ _),
    ← show edgeWord true = upstream from rfl,← show edgeWord false = downstream from rfl,
    h.edge1,h.inside,Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm]

theorem horizontal (j : Phase) (s t : Ind) :
    h.source.view.parallel U (which j) s t =
      (A.along G j s t:ℂ) / (G.N*G.N*(A.den*A.den):ℂ) := by
  simp only [View.parallel,Source.view,along,pre hu _ _ (first_ok _ _),
    ← show edgeWord true = upstream from rfl,← show edgeWord false = downstream from rfl,
    h.edge2,Int.cast_sum,Int.cast_mul,Finset.sum_div,div_mul_div_comm]

theorem edge (hg : G.Exact) (j : Phase) (a : Bool) (s t : Ind) :
    h.source.view.read U j a s t = (A.price G j a s t:ℂ) / (A.weight G:ℂ) := by
  have hn : (G.N:ℂ) ≠ 0 := by exact_mod_cast hg.scale.ne'
  have hb : (A.den:ℂ) ≠ 0 := by exact_mod_cast h.den_pos.ne'
  unfold View.read price
  split
  · split
    · exact h.central hu s t
    · rw [h.vertical hu,Band.weight]
      push_cast
      field_simp
  · rw [h.horizontal hu,Band.weight]
    push_cast
    field_simp

end Exact
end Band
end Nematic.Quilt
