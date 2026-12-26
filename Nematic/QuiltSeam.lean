module

public import Nematic.QuiltCopy
public import Nematic.QuiltChannel

/-!
# Seams and their one- and two-block marginals
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

variable {D X : Type} [Fintype D] [Fintype X] {n r i : ℕ}
  {S : Source D} {m l : Table X} {p : ℕ → ℕ → Leg → X} {U : Channel Leg}

/-- The right half of row r and the left half of row r+1. -/
def seam (p : ℕ → ℕ → Leg → X) (r i : ℕ) : Leg → X :=
  Sum.elim (p r i ∘ Sum.inr) (p (r+1) i ∘ Sum.inl)

namespace Stack
variable (h : Stack S n m p)
include h

theorem rep : Rep m := ensemble_family h.valid

theorem disjoint {r s i j : ℕ} (hr : r < n) (hs : s < n) (hi : i ≤ n)
    (hj : j ≤ n) {a b : Leg} (he : seam p r i a = seam p s j b) :
    r = s ∧ i = j ∧ a = b := by
  cases a <;> cases b
  · obtain ⟨hr',hi',ha⟩ := h.legal _ hr.le _ hs.le _ hi _ hj _ _ he
    exact ⟨hr',hi',congrArg Sum.inl (Sum.inr.inj ha)⟩
  · have ha := (h.legal _ hr.le _ hs _ hi _ hj _ _ he).2.2
    contradiction
  · have ha := (h.legal _ hr _ hs.le _ hi _ hj _ _ he).2.2
    contradiction
  · obtain ⟨hr',hi',ha⟩ := h.legal _ hr _ hs _ hi _ hj _ _ he
    exact ⟨Nat.succ.inj hr',hi',congrArg Sum.inr (Sum.inl.inj ha)⟩

def edge (h : Stack S n m p) (hr : r < n) (hi : i ≤ n) : Leg ↪ X :=
  ⟨seam p r i,fun _ _ he => (h.disjoint hr hr hi hi he).2.2⟩

end Stack

structure Joined (h : Stack S n m p) (U : Channel Leg) (l : Table X) : Prop where
  valid : l ∈ ensembles X
  one : ∀ r, ∀ hr : r < n, ∀ i, ∀ hi : i ≤ n, ∀ A,
    moment l (extendOp (h.edge hr hi) A) = moment m (extendOp (h.edge hr hi) (U.apply A))
  two : ∀ r, ∀ hr : r < n, ∀ i, ∀ hi : i ≤ n, ∀ s, ∀ hs : s < n, ∀ j, ∀ hj : j ≤ n,
    r ≠ s ∨ i ≠ j → ∀ A B,
    moment l (extendOp (h.edge hr hi) A * extendOp (h.edge hs hj) B) =
      moment m (extendOp (h.edge hr hi) (U.apply A) * extendOp (h.edge hs hj) (U.apply B))

theorem Stack.layer (h : Stack S n m p) (U : Channel Leg) : ∃ l, Joined h U l := by
  let I := Fin n × Fin (n+1)
  let f : I → Leg ↪ X := fun z => h.edge (r:=z.1) (i:=z.2) z.1.isLt (Nat.le_of_lt_succ z.2.isLt)
  have hd (z y : I) (hn : z ≠ y) (a b : Leg) : f z a ≠ f y b := by
    intro he
    obtain ⟨he',he'',_⟩ := h.disjoint z.1.isLt y.1.isLt
      (Nat.le_of_lt_succ z.2.isLt) (Nat.le_of_lt_succ y.2.isLt) (a:=a) (b:=b) he
    exact hn (Prod.ext (Fin.ext he') (Fin.ext he''))
  obtain ⟨l,hl,ho,ht⟩ := U.install f hd h.valid Finset.univ
  simp only [Channel.whenIn,Finset.mem_univ,ite_true] at ho ht
  refine ⟨l,hl,fun r hr i hi => ho (⟨r,hr⟩,⟨i,by omega⟩),?_⟩
  intro r hr i hi s hs j hj hn
  apply ht (⟨r,hr⟩,⟨i,by omega⟩) (⟨s,hs⟩,⟨j,by omega⟩)
  intro he
  exact hn.elim (fun h => h (congrArg (fun z : I => z.1.val) he))
    (fun h => h (congrArg (fun z : I => z.2.val) he))

theorem extend_unit (f : Leg ↪ X) (a : Leg) (s : Ind) :
    extendOp f (unitOp a s) = unitOp (f a) s := by
  simpa [relabel,wordOp] using extend_word f [(a,s)]

namespace Joined
variable {h : Stack S n m p} (g : Joined h U l)
include g

theorem bond (hr : r < n) (hi : i ≤ n) (a b : Leg) (s t : Ind) :
    l [(seam p r i a,s),(seam p r i b,t)] =
      moment m (extendOp (h.edge hr hi) (U.apply (unitOp a s * unitOp b t))) := by
  rw [← g.one,extend_mul,extend_unit,extend_unit,← (show Rep l from ensemble_family g.valid).word]
  simp only [wordOp_cons,wordOp_nil,mul_one]
  rfl

theorem across {q j : ℕ} (hr : r < n) (hi : i ≤ n) (hq : q < n) (hj : j ≤ n)
    (hn : r ≠ q ∨ i ≠ j) (a b : Leg) (s t : Ind) :
    l [(seam p r i a,s),(seam p q j b,t)] =
      moment m (extendOp (h.edge hr hi) (U.apply (unitOp a s)) *
        extendOp (h.edge hq hj) (U.apply (unitOp b t))) := by
  rw [← g.two r hr i hi q hq j hj hn,extend_unit,extend_unit,
    ← (show Rep l from ensemble_family g.valid).word]
  simp only [wordOp_cons,wordOp_nil,mul_one]
  rfl

end Joined
end Nematic.Quilt
