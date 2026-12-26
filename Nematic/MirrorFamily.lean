module

public import Nematic.MirrorBounds

/-!
# Uniformly bounded left and right operations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


abbrev Family (I : ℕ → Type) := ∀ n, M (I n)

variable {I : ℕ → Type} [∀ n, Fintype (I n)] {A B X Y : Family I}

def Light (X : Family I) := Limited (fun n => hs (X n) (X n))
def Fades (X : Family I) := Vanishes (fun n => hs (X n) (X n))

def Bounded (A : Family I) := ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in atTop,
  ∀ X : M (I n), hs (A n * X) (A n * X) ≤ c * hs X X

theorem Light.add (h : Light X) (k : Light Y) : Light (X+Y) :=
  add_bound (b:=fun _ => hs) (fun _ => hs_pos) h k

theorem Light.scale (h : Light X) (t : ℝ) : Light (t • X) :=
  scale_bound (b:=fun _ => hs) (fun _ => hs_pos) t h

theorem Light.adj (h : Light X) : Light (star X) := by
  change Limited (fun n => hs (X n)ᴴ (X n)ᴴ)
  simp only [hs_adj]
  exact h

theorem Fades.adj (h : Fades X) : Fades (star X) := by
  change Vanishes (fun n => hs (X n)ᴴ (X n)ᴴ)
  simp only [hs_adj]
  exact h

theorem Fades.light (h : Fades X) : Light X := Vanishes.limited h

theorem Fades.pair (h : Fades X) (k : Light Y) :
    Vanishes (fun n => hs (X n) (Y n)) :=
  cross_zero (b:=fun _ => hs) (fun _ => hs_pos) h k

theorem Light.pair (h : Light X) (k : Light Y) :
    Limited (fun n => |hs (X n) (Y n)|) :=
  (Limited.add h k).of_le (Eventually.of_forall fun _ => hs_pos.abs_le _ _)

theorem Bounded.left (ha : Bounded A) (hx : Light X) : Light (A*X) := by
  obtain ⟨c,hc,he⟩ := ha
  exact (Limited.mul hx hc).of_le (he.mono fun n hn => hn _)

theorem Bounded.right (ha : Bounded A) (hx : Light X) : Light (X * star A) := by
  simpa using (ha.left hx.adj).adj

theorem Bounded.act (ha : Bounded A) (hx : Fades X) : Fades (A*X) := by
  obtain ⟨c,_,he⟩ := ha
  exact (Vanishes.mul hx c).squeeze (fun _ => hs_pos.nn _) (he.mono fun n hn => hn _)

theorem Bounded.sand (ha : Bounded A) (hx : Fades X) :
    Fades (fun n => sandwich (A n) (X n) (A n)) := by
  have h : Fades (A * X * star A) := by simpa using (ha.act (ha.act hx).adj).adj
  exact h

theorem Bounded.one : Bounded (1 : Family I) := ⟨1,zero_le_one,by simp⟩

theorem Bounded.mul (h : Bounded A) (k : Bounded B) : Bounded (A*B) := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,hh⟩ := k
  refine ⟨c*d,mul_nonneg hc hd,?_⟩
  filter_upwards [he,hh] with n hn kn X
  rw [Pi.mul_apply,mul_assoc,mul_assoc]
  exact (hn _).trans (mul_le_mul_of_nonneg_left (kn _) hc)

theorem Bounded.add (h : Bounded A) (k : Bounded B) : Bounded (A+B) := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,hh⟩ := k
  refine ⟨2*c+2*d,by positivity,?_⟩
  filter_upwards [he,hh] with n hn kn X
  rw [Pi.add_apply,add_mul]
  exact (hs_pos.sum_le _ _).trans (by linarith only [hn X,kn X])

theorem Bounded.scale (h : Bounded A) (t : ℝ) : Bounded (t • A) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨t^2*c,by positivity,?_⟩
  filter_upwards [he] with n hn X
  rw [Pi.smul_apply,smul_mul_assoc,hs_pos.scale,hs_pos.scale',← mul_assoc,← sq,mul_assoc (t^2)]
  exact mul_le_mul_of_nonneg_left (hn X) (sq_nonneg t)

theorem Bounded.sub (h : Bounded A) (k : Bounded B) : Bounded (A-B) := by
  simpa [sub_eq_add_neg] using h.add (k.scale (-1))

end Nematic.RP
