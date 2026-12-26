module

public import Nematic.WireWords

/-!
# Summing free colours and eliminating a Kronecker delta
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


/-- A label outside the range of the summation denotes colour zero. -/
abbrev Paint := ℕ → C

def fill {n : ℕ} (u : Fin n → C) (i : ℕ) : C := if h : i < n then u ⟨i,h⟩ else 0

variable {M : Type} [AddCommMonoid M] {n m i j : ℕ}

def run (n : ℕ) (g : Paint → M) := ∑ u : Fin n → C, g (fill u)

@[simp] theorem run_zero (g : Paint → M) : run 0 g = g (fun _ => 0) := by
  simp [run]
  congr 1

theorem run_add (g h : Paint → M) (n : ℕ) :
    run n (fun u => g u + h u) = run n g + run n h :=
  Finset.sum_add_distrib

theorem run_congr {g h : Paint → M} (hh : ∀ x : Fin n → C, g (fill x) = h (fill x)) :
    run n g = run n h :=
  Fintype.sum_congr _ _ hh

theorem run_succ (g : Paint → M) (n : ℕ) :
    run (n+1) g = run n fun p => ∑ a : C, g (Function.update p n a) := by
  unfold run
  rw [← Equiv.sum_comp (Fin.snocEquiv (n:=n) (fun _ => C)) (fun u => g (fill u)),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro a
  congr 1
  change fill (Fin.snoc (α:=fun _ => C) u a) = _
  funext k
  rcases lt_trichotomy k n with h|h|h
  · rw [Function.update_of_ne h.ne, fill, fill, dite_eq_left (by omega), dite_eq_left h]
    exact Fin.snoc_castSucc (α:=fun _ => C) a u ⟨k,h⟩
  · subst k
    rw [Function.update_self,fill,dite_eq_left (by omega)]
    exact Fin.snoc_last (α:=fun _ => C) a u
  · rw [Function.update_of_ne h.ne',fill,fill,dite_eq_right (by omega),dite_eq_right (by omega)]

def glue (n : ℕ) (x y : Paint) (k : ℕ) := if k < n then x k else y (k-n)

theorem run_split (g : Paint → M) (n m : ℕ) :
    run (n+m) g = run n fun x => run m fun y => g (glue n x y) := by
  unfold run
  rw [← Equiv.sum_comp (Fin.appendEquiv n m) (fun u => g (fill u)),Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro u
  apply Fintype.sum_congr
  intro v
  congr 1
  change fill (Fin.append u v) = _
  funext k
  by_cases h : k < n
  · rw [glue,ite_eq_left h,fill,fill,dite_eq_left (by omega), dite_eq_left h]
    exact Fin.append_left u v ⟨k,h⟩
  rw [glue,ite_eq_right h,fill,fill]
  by_cases he : k < n+m
  · rw [dite_eq_left he,dite_eq_left (by omega)]
    have et : (⟨k,he⟩ : Fin (n+m)) = Fin.natAdd n (⟨k-n,by omega⟩ : Fin m) := by
      ext; simp; omega
    rw [et]
    exact Fin.append_right u v _
  · rw [dite_eq_right he,dite_eq_right (by omega)]

def transpose (a b k : ℕ) := if k = a then b else if k = b then a else k

theorem run_swap (hi : i < n) (hj : j < n) (g : Paint → M) :
    run n g = run n (fun p => g (p ∘ transpose i j)) := by
  let e := Equiv.swap (⟨i,hi⟩ : Fin n) ⟨j,hj⟩
  let E : (Fin n → C) ≃ (Fin n → C) := ⟨(· ∘ e),(· ∘ e.symm),
    fun u => by funext k; simp, fun u => by funext k; simp⟩
  symm
  apply Fintype.sum_equiv E
  intro x
  change g (fill x ∘ transpose i j) = g (fill (x ∘ e))
  congr 1
  funext k
  by_cases h : k < n
  · simp [fill,transpose,e,Equiv.swap_apply_def,h,Fin.ext_iff]
    split_ifs <;> simp_all
  · simp [fill,transpose,h,show k ≠ i by omega,show k ≠ j by omega]

/-- Merge wire i into wire j and move the last wire to the vacated place. -/
def join (n i j k : ℕ) := if k=i then j else if k=n then i else k

theorem run_join (g : Paint → M) (hi : i ≤ n) (hj : j < n) (h : j ≠ i) :
    run (n+1) (fun p => if p i = p j then g p else 0) =
      run n (fun p => g (p ∘ join n i j)) := by
  rw [run_swap (Nat.lt_succ_of_le hi) (Nat.lt_succ_self _),run_succ]
  apply run_congr
  intro x
  simp [transpose,h,hj.ne]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [transpose,join]
  by_cases he : k = n
  · subst k
    simp [transpose,join,hk,Ne.symm hk]
  simp [transpose,join,hk,he]

end Nematic.Diagram
