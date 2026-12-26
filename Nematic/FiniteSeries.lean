module

public import Nematic.SignedSpectrum

/-!
# Finite-range commutators, the exact boundary factor and the lattice Laplacian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

def impulse (x : Cell) : Cov := fun z => if z = x then 1 else 0

inductive Series : Cov → Symbol → Prop
  | single (x : Cell) : Series (impulse x) (cs x)
  | zero : Series 0 0
  | scale (a : ℝ) {f : Cov} {F : Symbol} : Series f F → Series (a • f) (a • F)
  | add {f g : Cov} {F G : Symbol} : Series f F → Series g G → Series (f+g) (F+G)

variable {a b : Cov} {A B : Symbol}

theorem Series.sub (ha : Series a A) (hb : Series b B) : Series (a-b) (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using ha.add (hb.scale (-1))

theorem Series.sum {ι : Type} {f : ι → Cov} {P : ι → Symbol} (s : Finset ι)
    (h : ∀ i ∈ s, Series (f i) (P i)) : Series (∑ i ∈ s, f i) (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Series.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Series.tabulate (F : Finset Cell) (ha : ∀ x ∉ F, a x = 0) :
    Series a (∑ x ∈ F, a x • cs x) := by
  have he : ∑ x ∈ F, a x • impulse x = a := by
    funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,impulse,mul_ite,mul_one,mul_zero,sum_ite_eq]
    split <;> first | rfl | exact (ha _ ‹_›).symm
  have ht := Series.sum (f:=fun i => a i • impulse i) (P:=fun i => a i • cs i)
    F (fun i _ => (Series.single i).scale (a i))
  rwa [he] at ht

theorem fejer_impulse (L : ℕ) (x : Cell) :
    fejer L (impulse x) = overlap L x • cs x := by
  ext k
  have h (u : Cell) : impulse x u * cs u k = if u=x then cs u k else 0 := by
    simp [impulse,ite_mul]
  simp only [fejer,poly,ContinuousMap.smul_apply,ContinuousMap.sum_apply,smul_eq_mul,h]
  rw [shift_sum L x (fun z => cs z k)]
  have := volume_pos L
  field_simp

theorem Series.limit (h : Series a A) : Tendsto (fun n => fejer n a) atTop (𝓝 A) := by
  induction h with
  | zero =>
    simp [fejer,poly]
  | single x =>
    simp only [fejer_impulse]
    simpa only [one_smul] using (overlap_limit x).smul (tendsto_const_nhds (x:=cs x))
  | @add f g F G _ _ hf hg =>
    have ha (n : ℕ) : fejer n (f+g) = fejer n f + fejer n g := by
      simp [fejer,poly,add_smul,sum_add_distrib,smul_add]
    simp_rw [ha]
    exact hf.add hg
  | @scale c f F _ hf =>
    have ha (n : ℕ) : fejer n (c • f) = c • fejer n f := by
      simp only [fejer,poly,Pi.smul_apply,smul_eq_mul,mul_smul,← smul_sum]
      rw [smul_comm]
    simp_rw [ha]
    exact hf.const_smul _

def stepAvg (z : Cell) (a : Cov) : Cov := fun x => (a (x+z)+a (x-z))/2

theorem Series.shift (h : Series a A) (z : Cell) : Series (stepAvg z a) (A * cs z) := by
  induction h with
  | zero =>
    rw [show stepAvg z 0 = 0 by ext; simp [stepAvg],zero_mul]
    exact Series.zero
  | single x =>
    have he : stepAvg z (impulse x) = (1/2:ℝ) • (impulse (x+z)+impulse (x-z)) := by
      ext y
      simp only [stepAvg,impulse,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
        ← eq_sub_iff_add_eq,sub_eq_iff_eq_add]
      ring
    rw [he,cs_mul]
    exact Series.scale _ ((Series.single _).add (Series.single _))
  | @add f g F G _ _ hf hg =>
    rw [show stepAvg z (f+g) = stepAvg z f + stepAvg z g by
      ext; simp only [stepAvg,Pi.add_apply]; ring,add_mul]
    exact hf.add hg
  | @scale c f F _ hf =>
    rw [show stepAvg z (c • f) = c • stepAvg z f by
      ext; simp only [stepAvg,Pi.smul_apply,smul_eq_mul]; ring,smul_mul_assoc]
    exact hf.scale _

theorem Series.drift (h : Series a A) : Series (Spectral.drift a) (edgeWeight*A) := by
  have hi : Spectral.drift a = a - (1/2:ℝ) •
      (stepAvg (step false) a + stepAvg (step true) a) := by
    ext z
    simp only [Spectral.drift,lap,Fintype.sum_bool,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
      stepAvg,smul_eq_mul]
    ring
  rw [hi,edgeWeight,gamma,mul_comm,mul_sub,mul_one,mul_smul_comm,mul_add]
  exact h.sub (((h.shift _).add (h.shift _)).scale _)

end Nematic.Spectral
