module

public import Nematic.RoomWord

/-!
# Real linear tests of the reflection inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror

structure Packet where
  α : Type
  s : Finset α
  c : α → ℝ
  w : α → Word Cell
  ok : ∀ i ∈ s, north (w i)

namespace Packet
variable {n : ℕ} {u : ℝ} {Z : Family Lab}

def act (p : Packet) : Family Lab := ∑ i ∈ p.s, p.c i • readWord (p.w i)

theorem test (hx : Near (doubleG (gen u)) (doubleX Z)) (p : Packet) :
    Test lattice Z p.act := by
  refine (Mult.sum hx p.s fun i hi => (word_test hx _ (p.ok i hi)).scale hx (p.c i)).eq ?_
  filter_upwards with n
  simp only [doubleA,act,Finset.sum_apply,Pi.smul_apply,twin_sum,twin_smul]

def pairing (ω : State) (p q : Packet) :=
  ∑ i ∈ p.s, ∑ j ∈ q.s, p.c i * q.c j * (ω (p.w i ++ relabel reflect (q.w j))).re

def readPair (n : ℕ) (v w : Word Cell) :=
  relabel (cut n).l (relabel (index n) v) ++ relabel (cut n).r (relabel (index n) w)

def approx (n : ℕ) (p q : Packet) : Table (Room n) →ₗ[ℝ] ℝ where
  toFun m := ∑ i ∈ p.s, ∑ j ∈ q.s, p.c i * q.c j * (m (readPair n (p.w i) (q.w j))).re
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c m := by
    simp only [Pi.smul_apply,Complex.smul_re,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
      mul_left_comm c]

theorem reads (ω : State) (p q : Packet) :
    ∀ᶠ n in atTop, approx n p q (pull (place n) ω) = pairing ω p q := by
  filter_upwards [eventually_all_finset p.s |>.mpr (fun i hi => index_good _ (p.ok i hi)),
    eventually_all_finset q.s |>.mpr (fun j hj => index_good _ (q.ok j hj))] with n hp hq
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have h : relabel (place n) (readPair n (p.w i) (q.w j)) =
      p.w i ++ relabel reflect (q.w j) := by
    unfold readPair
    exact (List.map_append ..).trans (congrArg₂ List.append (hp i hi).1 (hq j hj).2)
  simp only [pull,h]

def size (p q : Packet) := ∑ i ∈ p.s, ∑ j ∈ q.s, |p.c i * q.c j|

theorem estimate (ψ : Wave (Room n)) (hm : mass ψ = 1) (p q : Packet) :
    |approx n p q (pureMoments ψ)| ≤ size p q := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact (Complex.abs_re_le_norm _).trans ((moment_bound _ ψ).trans_eq hm)

theorem evaluates (ψ : Wave (Room n)) (p q : Packet) :
    approx n p q (pureMoments ψ) = cross ((cut n).pack ψ) (p.act n) (q.act n) := by
  change (∑ i ∈ p.s, ∑ j ∈ q.s, p.c i * q.c j *
    (pureMoments ψ (readPair n (p.w i) (q.w j))).re) = _
  simp only [readPair,word_cross,act,readWord,Finset.sum_apply,Pi.smul_apply,cross,
    conjTranspose_sum,conjTranspose_smul,star_trivial,Matrix.sum_mul,Matrix.mul_sum,
    trace_sum,Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp
  ring

end Packet
end Nematic.RP
