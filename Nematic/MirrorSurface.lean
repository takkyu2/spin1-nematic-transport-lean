module

public import Nematic.MirrorMove

/-!
# Finite boundary contributions to a commutator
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

structure Surface (G : ∀ n, Generator (I n) R) : Prop where
  good : ∀ n, (G n).Good
  bounded : ∀ i, Bounded (fun n => (G n).C i)
  stable : ∀ i, ∃ w, ∀ᶠ n in atTop, i ∈ (G n).S ∧ (G n).w i = w

def interaction (G : ∀ n, Generator (I n) R) (i : R) : Family I := fun n => (G n).C i
def deriv (G : ∀ n, Generator (I n) R) (A : Family I) : Family I :=
  fun n => bracket (G n).H (A n)
def Touch (G : ∀ n, Generator (I n) R) (A : Family I) :=
  ∃ s : Finset R, ∀ᶠ n in atTop, ∀ i ∈ (G n).S, i ∉ s → Commute (A n) ((G n).C i)

theorem Surface.collapse (h : Surface G) {s : Finset R} (f : R → ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ∀ i ∈ (G n).S, i ∉ s → f i n = 0) :
    ∃ w : R → ℝ, ∀ᶠ n in atTop, (∑ i ∈ (G n).S, (G n).w i * f i n) =
      ∑ i ∈ s, w i * f i n := by
  choose w hw using h.stable
  refine ⟨w,?_⟩
  filter_upwards [he,eventually_all_finset s |>.mpr (fun i _ => hw i)] with n hn kn
  rw [← Finset.sum_subset (show s ⊆ (G n).S from fun i hi => (kn i hi).1)
    (fun i hi h' => by rw [hn i hi h',mul_zero])]
  exact Finset.sum_congr rfl fun i hi => by rw [(kn i hi).2]

theorem Touch.add (h : Touch G A) (k : Touch G B) : Touch G (A+B) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨s ∪ t,?_⟩
  filter_upwards [hs,ht] with n hn kn i hi he
  simp only [Finset.mem_union,not_or] at he
  exact (hn _ hi he.1).add_left (kn _ hi he.2)

theorem Touch.mul (h : Touch G A) (k : Touch G B) : Touch G (A*B) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  refine ⟨s ∪ t,?_⟩
  filter_upwards [hs,ht] with n hn kn i hi he
  simp only [Finset.mem_union,not_or] at he
  exact (hn _ hi he.1).mul_left (kn _ hi he.2)

theorem Touch.scale (h : Touch G A) (t : ℝ) : Touch G (t • A) := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s,hs.mono fun _ hn i hi he => (hn i hi he).smul_left t⟩

theorem limited_sum {s : Finset R} {f : R → ℕ → ℝ} (h : ∀ i ∈ s, Limited (f i)) :
    Limited (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem shifted (h : Surface G) (ht : Touch G A) (ha : Bounded A) (hd : Bounded (deriv G A))
    (hx : Light X) (hy : Light Y) :
    Limited (fun n => |(G n).q (X n) ((A n)ᴴ * Y n) - (G n).q (A n * X n) (Y n)|) := by
  obtain ⟨s,href⟩ := ht
  let f (i : R) (n : ℕ) :=
    hs (sandwich (bracket ((G n).C i) (A n)) (X n) ((G n).C i)) (Y n)
  obtain ⟨w,hw⟩ := h.collapse (s:=s) f (href.mono fun n hn i hi he =>
    by simp [f,bracket_comm (hn i hi he).symm,sandwich,hs])
  have hf (i) : Limited (fun n => |w i| * |f i n|) := by
    have hc := h.bounded i
    exact ((hc.right ((((hc.mul ha).sub (ha.mul hc))).left hx)).pair hy).mul (abs_nonneg _)
  have he := limited_sum (s:=s) (f:=fun i n => |w i| * |f i n|) (fun i _ => hf i)
  apply (((hd.left hx).pair hy).add he).of_le
  filter_upwards [hw] with n hn
  rw [Generator.move,hn]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i => w i * f i n) s

end Nematic.RP
