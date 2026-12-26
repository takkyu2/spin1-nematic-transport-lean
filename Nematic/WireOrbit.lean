module

public import Nematic.WireGram

/-!
# Orbits of colour drawings under the eight square isometries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram.Square

open Finset


abbrev G := Bool × Bool × Bool
def unit : G := (false,false,false)

def flipAt (g : G) (i : Bool) := if i then g.2.2 else g.2.1
def perm (g : G) (i : Bool) := i ^^ g.1

def comp (g h : G) : G :=
  (g.1 ^^ h.1, flipAt g (perm h false) ^^ h.2.1,
   flipAt g (perm h true) ^^ h.2.2)

def inv (g : G) := (g.1,flipAt g (perm g false),flipAt g (perm g true))

theorem cancel : ∀ g h, comp (inv g) (comp g h) = h := by decide +kernel
theorem back : ∀ g h, comp g (comp (inv g) h) = h := by decide +kernel

def left (g : G) : G ≃ G where
  toFun := comp g
  invFun := comp (inv g)
  left_inv := cancel g
  right_inv := back g

def mv (g : G) := PointGroup.move g.1 g.2.1 g.2.2

theorem signed_comp (g h : G) (x : Cell) :
    mv (comp g h) x = mv g (mv h x) := by
  rcases x with ⟨_,_⟩
  rcases g with ⟨(_|_),(_|_),(_|_)⟩ <;> rcases h with ⟨(_|_),(_|_),(_|_)⟩ <;>
    simp [mv,comp,PointGroup.move,flipAt,perm]

def center : Cell := (16,16)

def lay (g : G) (x : ℕ) :=
  let a := x % 16
  let b := x / 64 % 16
  let c := if g.2.1 then 24-a else a+8
  let d := if g.2.2 then 24-b else b+8
  if g.1 then d+64*c else c+64*d

def rel (x : ℕ) : Cell := ((x%16:ℕ)-8,(x/64%16:ℕ)-8)

theorem site_lay (g : G) (x : ℕ) : site (lay g x) = center + mv g (rel x) := by
  rcases g with ⟨(_|_),(_|_),(_|_)⟩ <;>
    ext <;> simp [site,lay,mv,rel,center,PointGroup.move] <;> omega

abbrev act (g : G) (a : Drawing) : Drawing := ⟨a.n,a.arrows.map fun z => (lay g z.1,z.2)⟩

def here (g : G) (x : Cell) := (center - mv g center) + mv g x

theorem enter (g h : G) (x : ℕ) :
    site (lay (comp g h) x) = here g (site (lay h x)) := by
  rw [site_lay,here,site_lay,signed_comp]
  generalize mv h (rel x) = y
  rcases g with ⟨(_|_),(_|_),(_|_)⟩ <;>
    ext <;> simp [mv,center,PointGroup.move] <;> omega

theorem enter_words (g h : G) (k : ℕ) (a : Drawing) (p : Paint)
    (x : Fin a.n → C) :
    entry k (act (comp g h) a) p x = relabel (here g) (entry k (act h a) p x) := by
  simp [act,entry,colours,relabel,Function.comp_def,enter]

variable {ω : State}

theorem invariant (ht : TI ω) (hs : PointGroup.Symmetric ω) (g h l : G)
    (k : ℕ) (a b : Drawing) :
    kernel ω k (act (comp g h) a) (act (comp g l) b) =
      kernel ω k (act h a) (act l b) := by
  rw [kernel_eq,kernel_eq]
  apply run_congr
  intro p
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_congr
  intro y
  rw [enter_words,enter_words,← relabel_adjW,← relabel_append,
    show here g = ((center - mv g center)+·) ∘ mv g by rfl, ← relabel_comp,ht.2]
  exact congrArg Complex.re (congrFun (hs.act g.1 g.2.1 g.2.2) _)

theorem reduce (ht : TI ω) (hs : PointGroup.Symmetric ω) (g h : G)
    (k : ℕ) (a b : Drawing) :
    kernel ω k (act g a) (act (comp g h) b) =
      kernel ω k (act unit a) (act h b) := by
  have he : comp g unit = g := by rcases g with ⟨(_|_),(_|_),(_|_)⟩ <;> rfl
  simpa only [he] using invariant ht hs g unit h k a b

end Nematic.Diagram.Square
