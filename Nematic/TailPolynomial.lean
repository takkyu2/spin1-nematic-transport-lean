module

public import Nematic.GreenTail

/-!
# Coefficientwise certificates for rational upper and lower envelopes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

namespace Enclosure

abbrev Coeff := List ℤ
def ev (x : ℝ) : Coeff → ℝ
  | [] => 0
  | a :: p => (a:ℝ) + x * ev x p

def plus : Coeff → Coeff → Coeff
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b) :: plus p q

def mul (k : ℤ) (p : Coeff) := p.map fun a => k*a
def lin (c d : ℤ) (p : Coeff) := plus (mul c p) (0::mul d p)
def shift (a : ℤ) : Coeff → Coeff
  | [] => []
  | c::p => plus [c] (lin a 1 (shift a p))

def lift (a : ℤ) : ℕ → Coeff → Coeff
  | 0,p => p
  | n+1,p => lin a 1 (lift a n p)

theorem ev_plus (x : ℝ) (p q : Coeff) : ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih =>
    cases q
    · simp [ev,plus]
    · simp only [plus,ev,Int.cast_add,ih]; ring

theorem ev_mul (x : ℝ) (k : ℤ) (p : Coeff) : ev x (mul k p) = k * ev x p := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih =>
    rw [show mul k (a::p) = k*a :: mul k p from rfl,ev,ev,Int.cast_mul,ih]
    ring

theorem ev_lin (x : ℝ) (a b : ℤ) (p : Coeff) :
    ev x (lin a b p) = (a + b*x) * ev x p := by
  rw [lin,ev_plus,ev,ev_mul,ev_mul,Int.cast_zero]
  ring

theorem ev_shift (x : ℝ) (a : ℤ) (p : Coeff) :
    ev x (shift a p) = ev (a+x) p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [shift,ev_plus,ev_lin,ih,ev,ev,ev,Int.cast_one]
    ring

theorem ev_lift (x : ℝ) (a : ℤ) (n : ℕ) (p : Coeff) :
    ev x (lift a n p) = (a+x)^n * ev x p := by
  induction n with
  | zero => simp [lift]
  | succ n ih => rw [lift,ev_lin,ih,pow_succ,Int.cast_one]; ring

def ok (p : Coeff) := p.all (fun a => decide (0 ≤ a))

theorem ev_pos {p : Coeff} (h : ok p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ ev x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [ok,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

theorem ev_grow (p : Coeff) (d : ℕ) (hd : p.length ≤ d+1) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → |ev x p| ≤ C * x^d := by
  induction p generalizing d with
  | nil => exact ⟨0,fun x _ => by simp [ev]⟩
  | cons a p ih =>
    rw [List.length_cons] at hd
    cases d with
    | zero =>
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      exact ⟨|(a:ℝ)|,fun x _ => by simp [hp,ev]⟩
    | succ d =>
      obtain ⟨C,hC⟩ := ih d (by omega)
      refine ⟨|(a:ℝ)|+C,fun x hx => ?_⟩
      have he : 0 ≤ x := zero_le_one.trans hx
      rw [ev,add_mul]
      refine (abs_add_le ..).trans (add_le_add
        (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hx)) ?_)
      rw [abs_mul,abs_of_nonneg he,pow_succ,← mul_assoc,mul_comm x]
      exact mul_le_mul_of_nonneg_right (hC _ hx) he

def top (l : ℤ) (p : Coeff) :=
  lin (2*l+1) 2 (lin (2*l+3) 2 (lin (l+1) 1 (lin (l+2) 1 p)))
def bottom (l a b : ℤ) (p : Coeff) :=
  mul 4 (lin (l+2+a) 1 (lin (l+2-a) 1 (lin (l+2+b) 1 (lin (l+2-b) 1 p))))

theorem ev_top (x : ℝ) (l : ℤ) (p : Coeff) :
    ev x (top l p) = numer (l+x) * ev x p := by
  simp only [top,ev_lin,numer]
  push_cast
  ring

theorem ev_bottom (x : ℝ) (l a b : ℤ) (p : Coeff) :
    ev x (bottom l a b p) = denom a b (l+x) * ev x p := by
  simp only [bottom,ev_mul,ev_lin,denom]
  push_cast
  rw [sq_sub_sq,sq_sub_sq]
  ring

end Enclosure
end Nematic.Spectral
