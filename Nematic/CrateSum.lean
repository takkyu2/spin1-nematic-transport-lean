module

public import Nematic.CrateTurn
public import Nematic.CrateDot

/-!
# Mixed widths, exact equality checks and universal tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Crate

open Radix Finset

open Shape

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Shape X] [Shape Y] [Shape Z]


namespace Pack

def expand (w : ℕ) (p : Pack X) : ℤ := signedLine w (size X) p.width p.data

def put (X : Type) [Fintype X] [Shape X] (w : ℕ) (x : ℤ) : Pack X :=
  ⟨w,write w w (size X) x⟩

theorem put_eq {w : ℕ} (hw : 0<w) {f : ℕ → ℤ} (hf : ∀ j < size X, |f j| < 2^(w-1))
    (i : X) :
    (put X w (encode w (size X) f)).get i = f (pos i) := by
  rw [put,get,signed]
  exact (congrArg (· - (2:ℤ)^(w-1)) (recover hw hw le_rfl hf (Shape.lt i))).trans
    (add_sub_cancel_right ..)

theorem restore (p : Pack X) {w : ℕ} (hw : p.width+2 ≤ w) (i : X) :
    (put X w (expand w p)).get i = p.get i := by
  have h : 0 < w := by omega
  rw [expand,line_spec h (by omega),put_eq h]
  · rfl
  intro j _
  exact (signed_bound ..).trans_lt (pow_lt_pow_right₀ (by decide) (by omega))

def same (p q : Pack X) : Bool :=
  let w := max p.width q.width + 2
  expand w p == expand w q

theorem same_spec {p q : Pack X} (h : p.same q = true) (i : X) :
    p.get i = q.get i := by
  let w := max p.width q.width + 2
  have he : expand w p = expand w q := eq_of_beq h
  rw [← p.restore (w:=w) (by unfold w; omega),he,q.restore (by unfold w; omega)]

def plus (p q : Pack X) : Pack X :=
  let w := max p.width q.width + 3
  put X w (expand w p + expand w q)

theorem plus_eq (p q : Pack X) (i : X) :
    (p.plus q).get i = p.get i + q.get i := by
  let w := max p.width q.width + 3
  have hw : 0<w := by unfold w; omega
  change (put X w (expand w p + expand w q)).get i = _
  rw [expand,expand,line_spec hw (by unfold w; omega),line_spec hw (by unfold w; omega),
    ← encode_add,put_eq hw]
  · rfl
  intro j _
  have hp : |signed p.width p.data j| ≤ (2:ℤ)^(max p.width q.width) :=
    (signed_bound ..).trans (pow_le_pow_right₀ (by decide) (le_max_left ..))
  have hq : |signed q.width q.data j| ≤ (2:ℤ)^(max p.width q.width) :=
    (signed_bound ..).trans (pow_le_pow_right₀ (by decide) (le_max_right ..))
  refine (abs_add_le ..).trans_lt ((add_le_add hp hq).trans_lt ?_)
  rw [← mul_two,← pow_succ]
  exact pow_lt_pow_right₀ (by decide) (by unfold w; omega)

def zeros (X : Type) [Fintype X] [Shape X] : Pack X := put X 1 0

theorem zeros_eq (i : X) : (zeros X).get i = 0 := by
  conv_lhs => rw [zeros,show (0:ℤ) = encode 1 (size X) (fun _ => 0) by simp [encode]]
  exact put_eq (w:=1) (f:=fun _ => 0) (by decide) (by simp) i

end Pack

class Pick (X : Type) [Fintype X] [Shape X] where
  atIndex : ℕ → X
  section_eq : ∀ x, atIndex (pos x) = x

export Pick (atIndex)

instance {n : ℕ} [NeZero n] : Pick (Fin n) where
  atIndex i := ⟨i%n,Nat.mod_lt _ (NeZero.pos n)⟩
  section_eq x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

instance [Pick X] [Pick Y] : Pick (X × Y) where
  atIndex i := (atIndex (i % size X),atIndex (i / size X))
  section_eq
    | (x,y) => by
      change (atIndex ((pos x+size X*pos y)%size X),atIndex ((pos x+size X*pos y)/size X)) = _
      rw [(address (Shape.lt x) _).1,(address (Shape.lt x) _).2,
        Pick.section_eq,Pick.section_eq]

def loop [Pick X] (f : X → Bool) := testAll (fun i => f (atIndex i)) (size X)

theorem loop_eq [Pick X] {f : X → Bool} (h : loop f = true) (x : X) : f x = true := by
  have := all_spec h _ (Shape.lt x)
  simpa only [Pick.section_eq] using this

def total [Pick X] (f : X → ℤ) := addUp (fun i => f (atIndex i)) (size X)

theorem total_eq [Pick X] (f : X → ℤ) : total f = ∑ x, f x := by
  rw [total,addUp_spec,← Shape.sum (X:=X)]
  simp only [Pick.section_eq]

end Nematic.Crate
