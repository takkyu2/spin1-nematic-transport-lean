module

public import Nematic.RoomSquare

/-!
# Lifting arbitrary ordered words into the reflected box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

variable {I X : Type} [Fintype I] [Fintype X]

theorem word_cross (d : Cut X I) (ψ : Wave X) (v w : Word I) :
    (pureMoments ψ (relabel d.l v ++ relabel d.r w)).re =
    cross (d.pack ψ) (wordOp v) (wordOp w) := by
  have he : d.Acting 1 1 1 := fun ψ => by simp
  have hl : d.Acting (wordOp (relabel d.l v)) (wordOp v) 1 := by
    induction v with
    | nil => simpa [wordOp] using he
    | cons z v ih =>
      rcases z with ⟨x,a⟩
      simpa [wordOp] using (d.act_l x a).mul ih
  have hr : d.Acting (wordOp (relabel d.r w)) 1 (wordOp w) := by
    induction w with
    | nil => simpa [wordOp] using he
    | cons z w ih =>
      rcases z with ⟨x,a⟩
      simpa [wordOp] using (d.act_r x a).mul ih
  simpa only [pureMoments,wordOp_append,mul_one,one_mul] using (hl.mul hr).ev ψ

def north (w : Word Cell) := ∀ z ∈ w, 0 ≤ z.1.1

def index (n : ℕ) (x : Cell) : Half n :=
  if h : x ∈ region n then ⟨x,h⟩ else ⟨0,in_region.mpr (by simp [radius])⟩

theorem index_good (w : Word Cell) (hw : north w) :
    ∀ᶠ n in atTop, relabel (place n) (relabel (cut n).l (relabel (index n) w)) = w ∧
    relabel (place n) (relabel (cut n).r (relabel (index n) w)) = relabel reflect w := by
  induction w with
  | nil => simp
  | cons z w ih =>
    rcases z with ⟨x,a⟩
    have hx : 0 ≤ x.1 := hw _ List.mem_cons_self
    filter_upwards [in_region_eventually hx,ih (fun j h => hw j (List.mem_cons_of_mem _ h))]
      with n hn he
    simp only [relabel_cons,he.1,he.2]
    rw [index,dite_eq_left hn]
    exact ⟨rfl,rfl⟩

abbrev Lab (n : ℕ) := Config (Half n)
def readWord (w : Word Cell) : Family Lab := fun n => wordOp (relabel (index n) w)

variable {u : ℝ} {Z : Family Lab}

theorem word_test (hx : Near (doubleG (gen u)) (doubleX Z)) (w : Word Cell) (hw : north w) :
    Test lattice Z (readWord w) := by
  induction w with
  | nil =>
    exact (Mult.one _).eq (Eventually.of_forall fun n => by
      simp [doubleA,readWord,wordOp]
      ext i j : 1
      cases i <;> cases j <;> simp [twin,diag2,Matrix.one_apply])
  | cons z w ih =>
    rcases z with ⟨x,a⟩
    have hp := (square u).full hx (marker_spec _) x a
    refine (hp.mul (ih (fun j h => hw j (List.mem_cons_of_mem _ h)))).eq ?_
    have hh : 0 ≤ x.1 := hw _ List.mem_cons_self
    filter_upwards [in_region_eventually hh] with n hn
    simp [lattice,rawPlane,doubleA,readWord,entry,hn,index,wordOp,twin_mul]

end Nematic.RP
