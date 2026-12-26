module

public import Nematic.WireSum

/-!
# Joining incident legs in a diagram of matrix units
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


/-- The radix describes a chart, not a period. -/
def site (i : ℕ) : Cell := ((i%64 : ℕ), (i/64 : ℕ))

theorem site_inj : Function.Injective site := by
  intro a b h
  simp [site] at h
  omega

abbrev Wire := ℕ × ℕ × ℕ
abbrev Wires := List Wire
abbrev Rename := ℕ → ℕ

def colours (p : Paint) (w : Wires) : Word Cell :=
  w.map fun z => (site z.1, p z.2.1, p z.2.2)

def moveLegs (r : Rename) (w : Wires) : Wires :=
  w.map fun z => (z.1, r z.2.1, r z.2.2)

@[simp] theorem colours_append (p : Paint) (w u : Wires) :
    colours p (w++u) = colours p w ++ colours p u := by simp [colours]

@[simp] theorem colours_cons (p : Paint) (w : Wires) (x i j : ℕ) :
    colours p ((x,i,j)::w) = (site x,p i,p j)::colours p w := rfl

@[simp] theorem colours_move (p : Paint) (r : Rename) (w : Wires) :
    colours p (moveLegs r w) = colours (p ∘ r) w := by
  simp [moveLegs,colours,Function.comp_def]

@[simp] theorem move_move (r s : Rename) (w : Wires) :
    moveLegs r (moveLegs s w) = moveLegs (r ∘ s) w := by
  simp [moveLegs,Function.comp_def]

def value (ω : State) (n : ℕ) (w : Wires) := run n fun p => (ω (colours p w)).re

/-- A site already present gives a single new equality of colours. -/
def insertUnit (z : Wire) : Wires → Wires × ℕ × ℕ
  | [] => ([z],0,0)
  | t :: w =>
    if z.1 = t.1 then ((z.1,z.2.1,t.2.2)::w,z.2.2,t.2.1)
    else if z.1 < t.1 then (z::t::w,0,0)
    else let a := insertUnit z w
         (t::a.1,a.2)

variable {ω : State}

theorem insertUnit_spec (h : Local ω) (p : Paint) (u : Word Cell) (z : Wire) (w : Wires) :
    let a := insertUnit z w
    ω (u ++ colours p (z::w)) =
      if p a.2.1 = p a.2.2 then ω (u ++ colours p a.1) else 0 := by
  rcases z with ⟨x,i,j⟩
  induction w generalizing u with
  | nil => simp [insertUnit]
  | cons t w ih =>
    rcases t with ⟨y,k,l⟩
    by_cases hx : x = y
    · subst y
      simpa [insertUnit] using close h u (colours p w) (site x) (p i) (p j) (p k) (p l)
    by_cases hy : x < y
    · simp [insertUnit,hx,hy]
    simp only [insertUnit,hx,hy,ite_false,colours_cons]
    rw [switch h _ _ (site_inj.ne hx)]
    simpa only [List.append_assoc,List.singleton_append,colours_cons] using
      ih (u ++ [(site y,p k,p l)])

structure Network where
  count : ℕ
  rename : Rename
  word : Wires

def fuse (a : Network) (z : Wire) : Network :=
  let t := (z.1,a.rename z.2.1,a.rename z.2.2)
  let (w,i,j) := insertUnit t a.word
  if i = j then ⟨a.count,a.rename,w⟩
  else if max i j < a.count then
    let r := join (a.count-1) (max i j) (min i j)
    ⟨a.count-1,r ∘ a.rename,moveLegs r w⟩
  else ⟨a.count,a.rename,t::a.word⟩

theorem pair_sum (n i j : ℕ) (hij : i ≠ j) (hn : max i j < n) (g : Paint → ℝ) :
    run n (fun p => if p i = p j then g p else 0) =
      run (n-1) (fun p => g (p ∘ join (n-1) (max i j) (min i j))) := by
  cases n with
  | zero => omega
  | succ n =>
    rcases lt_or_gt_of_ne hij with lt|gt
    · rw [max_eq_right lt.le,min_eq_left lt.le]
      simp_rw [show ∀ p : Paint, p i = p j ↔ p j = p i from fun p => eq_comm]
      exact run_join g (by omega) (by omega) lt.ne
    · rw [max_eq_left gt.le,min_eq_right gt.le]
      exact run_join g (by omega) (by omega) gt.ne

theorem fuse_spec (h : Local ω) (u : Wires) (a : Network) (z : Wire) :
    let b := fuse a z
    value ω a.count (moveLegs a.rename (u++[z]) ++ a.word) =
      value ω b.count (moveLegs b.rename u ++ b.word) := by
  rcases z with ⟨x,i,j⟩
  let t : Wire := (x,a.rename i,a.rename j)
  have hh : moveLegs a.rename (u++[(x,i,j)]) ++ a.word =
      moveLegs a.rename u ++ t::a.word := by simp [moveLegs,t]
  rw [hh]
  dsimp only [fuse]
  generalize he : insertUnit (x,a.rename i,a.rename j) a.word = z
  rcases z with ⟨w,k,l⟩
  have hv (p : Paint) :
      (ω (colours p (moveLegs a.rename u ++ t::a.word))).re =
      if p k = p l then (ω (colours p (moveLegs a.rename u ++ w))).re else 0 := by
    have hf := insertUnit_spec h p (colours p (moveLegs a.rename u)) t a.word
    rw [show insertUnit t a.word = (w,k,l) from he] at hf
    rw [colours_append,colours_append,hf]
    split <;> rfl
  by_cases hk : k = l
  · simp only [hk,ite_true,value,hv]
  by_cases hl : max k l < a.count
  · simp only [hk,hl,ite_true,ite_false,value,hv]
    rw [pair_sum _ _ _ hk hl]
    apply run_congr
    intro v
    simp [Function.comp_assoc]
  · simp only [hk,hl,ite_false,t]

def simplify (n : ℕ) : Wires → Network
  | [] => ⟨n,id,[]⟩
  | z::w => fuse (simplify n w) z

theorem simplify_spec (h : Local ω) (n : ℕ) (w u : Wires) :
    let b := simplify n w
    value ω n (u ++ w) = value ω b.count (moveLegs b.rename u ++ b.word) := by
  induction w generalizing u with
  | nil => simp [simplify,moveLegs]
  | cons z w ih =>
    exact (show value ω n (u ++ z::w) = _ by
      simpa only [List.append_assoc,List.singleton_append] using ih (u++[z])).trans
        (fuse_spec h u (simplify n w) z)

end Nematic.Diagram
