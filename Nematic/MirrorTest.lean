module

public import Nematic.MirrorDouble

/-!
# Approximate reflection inequalities without a symmetry hypothesis on the wave
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder

open Mirror
variable {I : ℕ → Type} [∀ n, Fintype (I n)] {R : Type}
  {G : ∀ n, Generator (I n) R} {A B X Y : Family I}
  {u : ℝ} {D : Plane (fun n => Twice (I n))}

def doubleG (G : ∀ n, Generator (I n) R) := fun n => (G n).twice
def doubleX (X : Family I) : Family (fun n => Twice (I n)) := fun n => hat (X n)
def doubleA (A : Family I) : Family (fun n => Twice (I n)) := fun n => twin (A n)
def marker (I : ℕ → Type) : Family (fun n => Twice (I n)) := fun n => sign (I n)

theorem marker_spec (G : ∀ n, Generator (I n) R) : Marker (doubleG G) (marker I) where
  self := funext fun _ => sign_adj _
  unit := by
    have he : star (marker I) = marker I := funext fun _ => sign_adj _
    rw [he]
    funext n
    simp only [Pi.mul_apply,marker,sign_sq,Pi.one_apply]
    ext i j : 1
    simp [Matrix.one_apply]
  bound := by
    refine ⟨1,zero_le_one,Eventually.of_forall fun n Y => ?_⟩
    rw [hs_left,marker,← Matrix.mul_assoc,sign_adj,sign_sq,one_mul,one_mul]
  touch := ⟨∅,Eventually.of_forall fun _ _ _ _ => sign_comm _⟩
  const := funext fun _ => bracket_comm (sign_comm _).symm

theorem marker_null (X : Family I) : Null (doubleX X) (marker I) := by
  simp only [Null,doubleX,marker,sign_null,Vanishes,tendsto_const_nhds]

theorem first_block_bound (h : Bounded (doubleA A)) :
    Bounded (fun n => diag2 (A n) 0) := by
  have he : Bounded (fun n => diag2 (1 : M (I n)) 0) := by
    refine ⟨1,zero_le_one,Eventually.of_forall fun n Y => ?_⟩
    rw [one_mul]
    exact hs_projection (by simp [diag2,fromBlocks_conjTranspose,fromBlocks_multiply]) _
  apply (he.mul h).of_eventuallyEq
  filter_upwards with n
  simp [doubleA,twin,diag2,fromBlocks_multiply]

theorem double_near (h : Surface (doubleG G)) (hg : ∀ n, (G n).Good)
    (hm : Light X) (hl : Low G X) : Near (doubleG G) (doubleX X) := by
  refine ⟨h,fun n => hat_positive _,?_,?_⟩
  · simp only [Light,doubleX,hat_mass]
    exact Limited.mul hm (by norm_num)
  · exact (Vanishes.mul hl 4).squeeze (fun n => (h.good n).nn _)
      (Eventually.of_forall fun n => Generator.amplify_le (hg n) _)

def Test (D : Plane (fun n => Twice (I n))) (X A : Family I) :=
  Mult (atoms D (marker I)) (doubleX X) (doubleA A)

theorem Test.compare (hx : Near (doubleG G) (doubleX X)) (hd : Square (doubleG G) u D)
    (ha : Test D X A) (hb : Test D X B) :
    Vanishes (fun n => cross (left (X n)) (A n) (B n) - cross (X n) (A n) (B n)) := by
  have h := hd.core hx.toSurface (marker_spec _)
  have hn := hb.2 _ (.atom (Or.inl rfl)) (marker_null _)
  apply (hn.pair hx (first_block_bound (ha.1.acts h).bound)).congr
  exact Eventually.of_forall fun n => sign_test ..

theorem linear_bound {V : Type} [AddCommGroup V] [Module ℝ V] {b : V → V → ℝ}
    (h : Positive b) (A B : V) : 2*b A B ≤ b A A + b B B := by
  have hh := h.nn (A-B)
  rw [h.diff] at hh
  linarith

theorem Test.reflected (hx : Near (doubleG G) (doubleX X)) (hd : Square (doubleG G) u D)
    (ha : Test D X A) (hb : Test D X B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 2 * cross (X n) (A n) (B n) <
      cross (X n) (A n) (A n) + cross (X n) (B n) (B n) + ε := by
  have hf := ((ha.compare hx hd ha).add (hb.compare hx hd hb)).sub ((ha.compare hx hd hb).mul 2)
  filter_upwards [hf.small hε] with n hn
  have hh : 2 * cross (left (X n)) (A n) (B n) ≤
      cross (left (X n)) (A n) (A n) + cross (left (X n)) (B n) (B n) :=
    linear_bound (gram_pos (left_pos _)) _ _
  linarith only [hh,hn]

end Nematic.RP
