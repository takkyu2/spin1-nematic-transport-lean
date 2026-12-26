module

public import Nematic.WireFuse

/-!
# Eliminating trivial summations, traces and closed colour loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram


variable {ω : State}

def absent (n : ℕ) (w : Wires) :=
  w.all fun e => e.2.1 != n && e.2.2 != n

theorem skip (n : ℕ) (w : Wires) (h : absent n w = true) (p : Paint) (a : C) :
    colours (Function.update p n a) w = colours p w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rcases z with ⟨x,i,j⟩
    simp [absent] at h
    rw [colours_cons,Function.update_of_ne h.1.1,Function.update_of_ne h.1.2,
      ih (by simpa [absent] using h.2), colours_cons]

theorem loop_eq (n : ℕ) (w : Wires) (h : absent n w = true) :
    value ω (n+1) w = 3 * value ω n w := by
  unfold value
  rw [run_succ]
  simp only [skip n w h]
  simp [C,run,Finset.mul_sum]

theorem trace_eq (h : Local ω) (n x : ℕ) (u v : Wires) (hu : absent n u = true)
    (hv : absent n v = true) :
    value ω (n+1) (u ++ (x,n,n)::v) = value ω n (u ++ v) := by
  unfold value
  rw [run_succ]
  apply run_congr
  intro y
  simp only [colours_append, colours_cons,skip n u hu,skip n v hv,Function.update_self]
  rw [← Complex.re_sum,erase h]

def peel (n : ℕ) : Wires → Option (ℕ × Wires)
  | [] => some (3,[])
  | (x,i,j)::w =>
    if i = n then
      if j = n && absent n w then some (1,w) else none
    else if j = n then none
    else (peel n w).map fun a => (a.1,(x,i,j)::a.2)

theorem peel_spec (h : Local ω) (n : ℕ) (w u : Wires) (hu : absent n u = true)
    (d : ℕ) (v : Wires) (hh : peel n w = some (d,v)) :
    value ω (n+1) (u ++ w) = d * value ω n (u ++ v) := by
  induction w generalizing u v with
  | nil =>
    simp only [peel,Option.some.injEq,Prod.mk.injEq] at hh
    rcases hh with ⟨rfl,rfl⟩
    simpa using loop_eq (ω:=ω) n u hu
  | cons z w ih =>
    rcases z with ⟨x,i,j⟩
    by_cases hi : i = n
    · subst i
      simp only [peel,ite_true] at hh
      split at hh
      next ha =>
        simp at ha hh
        rcases ha with ⟨he,hv⟩
        subst j
        rcases hh with ⟨rfl,rfl⟩
        simpa using trace_eq h n x u w hu hv
      next => contradiction
    by_cases hj : j = n
    · simp [peel,hi,hj] at hh
    simp only [peel,hi,hj,ite_false] at hh
    obtain ⟨⟨k,l⟩,hl,he⟩ := Option.map_eq_some_iff.mp hh
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    have ht : absent n (u ++ [(x,i,j)]) = true := by
      simp only [absent] at hu ⊢
      simp [hu,hi,hj]
    simpa only [List.append_assoc,List.singleton_append] using ih _ ht l hl

def closeAll : ℕ → ℕ → Wires → Option (ℕ × Wires)
  | 0, _, w => some (1,w)
  | k+1, n, w => do
    let (a,u) ← peel (n+k) w
    let (b,v) ← closeAll k n u
    return (a*b,v)

theorem closeAll_spec (h : Local ω) (k n : ℕ) (w : Wires) (d : ℕ) (v : Wires)
    (hh : closeAll k n w = some (d,v)) :
    value ω (n+k) w = d * value ω n v := by
  induction k generalizing d w with
  | zero =>
    simp [closeAll] at hh
    rcases hh with ⟨rfl,rfl⟩
    simp
  | succ k ih =>
    obtain ⟨⟨a,u⟩,ha⟩ : ∃ z, peel (n+k) w = some z := by
      cases hp : peel (n+k) w with
      | some z => exact ⟨_,rfl⟩
      | none => simp [closeAll,hp] at hh
    obtain ⟨⟨b,t⟩,hb⟩ : ∃ z, closeAll k n u = some z := by
      cases hp : closeAll k n u with
      | some z => exact ⟨_,rfl⟩
      | none => simp [closeAll,ha,hp] at hh
    simp [closeAll,ha,hb] at hh
    rcases hh with ⟨rfl,rfl⟩
    have he := peel_spec h (n+k) w [] rfl a u ha
    simp only [List.nil_append] at he
    rw [← Nat.add_assoc,he,ih u b hb,Nat.cast_mul,mul_assoc]

def rewire (n : ℕ) : List (ℕ × ℕ) → Wires → Wires
  | [], w => w
  | (i,j)::p,w =>
    if i<n && j<n then rewire n p (moveLegs (transpose i j) w)
    else rewire n p w

theorem rewire_spec (n : ℕ) (p : List (ℕ × ℕ)) (w : Wires) :
    value ω n (rewire n p w) = value ω n w := by
  induction p generalizing w with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨i,j⟩
    rw [rewire]
    split
    next h =>
      simp at h
      rw [ih]
      unfold value
      rw [run_swap h.1 h.2 (fun x => (ω (colours x w)).re)]
      simp only [colours_move]
    next => exact ih w

end Nematic.Diagram
