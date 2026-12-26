module

public import Nematic.QuiltUnits

/-!
# Four vertical and four horizontal bonds in the joined array
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D X : Type} [Fintype D] [Fintype X] {n r i : ℕ}
  {S : Source D} {m l : Table X} {p : ℕ → ℕ → Leg → X} {U : Channel Leg}

/-- Exact strip data. The first index on a seam is fed by the right half
of the strip below. The second is fed by the left half of the strip above. -/
structure View where
  low : Slot → ℂ
  high : Slot → ℂ
  inside : Slot → Slot → ℂ
  low2 : Slot → Slot → ℂ
  high2 : Slot → Slot → ℂ

def Source.view (S : Source D) : View where
  low x := S.single (upstream x)
  high x := S.single (downstream x)
  inside x y := S.single (unit x y)
  low2 x y := S.double (upstream x) (upstream y)
  high2 x y := S.double (downstream x) (downstream y)

abbrev Pair := Ind → Ind → ℂ

namespace View
variable (V : View) (G : Channel Leg)

def joined (a b : Leg) (s t : Ind) : ℂ :=
  ∑ x, ∑ y, entry (G.apply (unitOp a s * unitOp b t)) x y * (V.low x * V.high y)

def bridge (s t : Ind) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ w, entry (G.apply (unitOp (.inr true) s)) x y *
    entry (G.apply (unitOp (.inl true) t)) z w * (V.low x * V.inside y z * V.high w)

def parallel (a : Leg) (s t : Ind) : ℂ :=
  ∑ x, ∑ y, ∑ z, ∑ w, entry (G.apply (unitOp a s)) x y *
    entry (G.apply (unitOp a t)) z w * (V.low2 x z * V.high2 y w)
end View

namespace Joined
variable {h : Stack S n m p} (g : Joined h U l)
include g

theorem side (hr : r < n) (hi : i ≤ n) (a b : Leg) (s t : Ind) :
    l [(seam p r i a,s),(seam p r i b,t)] = S.view.joined U a b s t := by
  rw [g.bond hr hi,expand_one m h.rep]
  simp only [h.lift1 hr hi,View.joined,Source.view]

theorem link (hr : r+1 < n) (hi : i ≤ n) (s t : Ind) :
    l [(seam p r i (.inr true),s),(seam p (r+1) i (.inl true),t)] = S.view.bridge U s t := by
  rw [g.across (by omega) hi hr hi (.inl (by omega)),expand_two m h.rep]
  simp only [h.lift2 hr hi,View.bridge,Source.view]

theorem line (hr : r < n) (hi : i < n) (a : Leg) (s t : Ind) :
    l [(seam p r i a,s),(seam p r (i+1) a,t)] = S.view.parallel U a s t := by
  rw [g.across hr hi.le hr hi (.inr (by omega)),expand_two m h.rep]
  simp only [h.lift3 hr hi,View.parallel,Source.view]

end Joined

abbrev Phase := Fin 4
def phase (y : ℕ) : Phase := ⟨y%4,Nat.mod_lt _ (by decide)⟩
def which (a : Phase) : Leg :=
  if a = 0 then .inl true else if a = 1 then .inl false else
    if a = 2 then .inr false else .inr true

def position (p : ℕ → ℕ → Leg → X) (i y : ℕ) := seam p (y/4) i (which (phase y))

def View.read (V : View) (G : Channel Leg) (j : Phase) (a : Bool) : Pair :=
  if a then
    if j = 3 then V.bridge G else V.joined G (which j) (which (j+1))
  else V.parallel G (which j)

theorem Joined.localRead {h : Stack S n m p} (g : Joined h U l)
    {y : ℕ} (hy : y/4+1 < n) (hi : i < n) (a : Bool) (s t : Ind) :
    l [(position p i y,s),(if a then position p i (y+1) else position p (i+1) y,t)] =
      S.view.read U (phase y) a s t := by
  unfold position View.read
  cases a
  · exact g.line (by omega) hi _ _ _
  · simp only [ite_true]
    by_cases he : phase y = 3
    · have hu : y%4=3 := congrArg Fin.val he
      have ha : phase (y+1) = 0 := by apply Fin.ext; change (y+1)%4 = 0; omega
      rw [ite_eq_left he,he,show (y+1)/4 = y/4+1 by omega,ha]
      exact g.link hy hi.le _ _
    · have hu : y%4≠3 := fun e => he (Fin.ext e)
      rw [ite_eq_right he,show (y+1)/4=y/4 by omega,
        show phase (y+1) = phase y + 1 by
          apply Fin.ext; rw [Fin.val_add]; change (y+1)%4 = (y%4+1)%4; omega]
      exact g.side (by omega) hi.le _ _ _ _

end Nematic.Quilt
