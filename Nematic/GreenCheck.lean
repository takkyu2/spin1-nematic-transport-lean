module

public import Nematic.TailPolynomial

/-!
# Certification of a rational approximation on the entire unbounded tail
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

namespace Enclosure

structure Major where
  d : ℕ
  D : ℕ
  p : Coeff

def ratio (r : Major) (n : ℕ) := ev n r.p / (r.D * (n:ℝ)^r.d)

def test (x : Cell) (l : ℕ) (s : ℤ) (r : Major) :=
  let a := x.1+x.2
  let b := x.1-x.2
  let q := plus (lift l r.d [s*r.D]) (mul (-1) (shift l r.p))
  decide (0 < l ∧ 0 < r.D ∧ a.natAbs ≤ l ∧ b.natAbs ≤ l ∧ r.p.length ≤ r.d+2) &&
    ok (plus (top l (lift l r.d (shift (l+2) r.p)))
      (bottom l a b (lift (l+2) r.d q)))

theorem test_sound (x : Cell) (l : ℕ) (s : ℤ) (r : Major) (h : test x l s r) :
    Tail x l s (ratio r) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hD,ha,hb,hp⟩,hok⟩ := h
  have hd : (0:ℝ) < r.D := by exact_mod_cast hD
  refine ⟨ha,hb,?_,?_⟩
  · obtain ⟨C,hC⟩ := ev_grow _ (r.d+1) hp
    refine ⟨C/r.D,fun n hn => ?_⟩
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hl.trans_le hn
    have h0 : (0:ℝ) < n := by linarith
    have hh := hC _ hn'
    rw [ratio,abs_div,abs_of_pos (by positivity : (0:ℝ) < r.D*(n:ℝ)^r.d),
      div_le_iff₀ (by positivity)]
    exact hh.trans_eq (by rw [pow_succ]; field_simp)
  intro n hn
  have hx : (0:ℝ) ≤ (n:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hn)
  have h0 : (0:ℝ) < n := by exact_mod_cast hl.trans_le hn
  have hh := ev_pos hok hx
  simp only [ev_plus,ev_top,ev_bottom,ev_lift,ev_shift,ev_mul,ev] at hh
  push_cast at hh
  rw [show (l:ℝ)+(n-l) = n by ring,show (l:ℝ)+2+(n-l) = n+2 by ring,
    mul_zero,add_zero] at hh
  have ht : 0 < (r.D:ℝ) * (n:ℝ)^r.d * ((n:ℝ)+2)^r.d := by positivity
  rw [ratio,ratio]
  push_cast
  apply le_of_mul_le_mul_left _ ht
  rw [mul_left_comm, mul_sub]
  field_simp
  linear_combination hh

end Enclosure
end Nematic.Spectral
