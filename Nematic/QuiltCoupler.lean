module

public import Nematic.QuiltRead

/-!
# A contraction on four spins completed by a pure reset
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Quilt

open Strip

open Matrix

abbrev Mark := Column → Option Column

def first (a : Leg) (s : Ind) : Mark := fun u =>
  if u a = s.1 then some (Function.update u a s.2) else none

def second (a b : Leg) (s t : Ind) : Mark := fun u =>
  if u a = s.1 then first b t (Function.update u a s.2) else none

def Encodes (p : Mark) (A : Op Leg) :=
  ∀ u v, A u v = if p u = some v then 1 else 0

theorem advance (j : Leg) (i : Ind) (w : Word Leg) (s t : Column) :
    wordOp ((j,i)::w) s t = if s j=i.1 then wordOp w (Function.update s j i.2) t else 0 := by
  rw [word_more]
  congr 1
  congr 4
  exact Subsingleton.elim ..

theorem first_ok (a : Leg) (s : Ind) : Encodes (first a s) (unitOp a s) := by
  intro u v
  have h := advance a s [] u v
  simp only [wordOp_cons,wordOp_nil,mul_one,Matrix.one_apply] at h
  rw [h]
  by_cases he : u a = s.1 <;> simp [first,he]

theorem second_ok (a b : Leg) (s t : Ind) :
    Encodes (second a b s t) (unitOp a s * unitOp b t) := by
  intro u v
  have h := advance a s [(b,t)] u v
  simp only [wordOp_cons,wordOp_nil,mul_one] at h
  rw [h,first_ok b t]
  by_cases he : u a = s.1 <;> simp [second,he]

structure Gate where
  V : Column → Column → ℤ
  R : Column → Column → ℤ
  N : ℤ

namespace Gate

variable (G : Gate)

def takeRow (p : Mark) (u t : Column) : ℤ := ((p u).map fun v => G.V v t).getD 0

def bill (p : Mark) (s t : Column) : ℤ :=
  (∑ u, G.V u s * G.takeRow p u t) + if p 0 = some 0 then G.R s t else 0

structure Exact (G : Gate) : Prop where
  scale : 0 < G.N
  good : Admissible G.R
  norm : ∀ s t, (∑ u, G.V u s * G.V u t) + G.R s t = if s=t then G.N else 0

def Lift (G : Gate) (U : Channel Leg) : Prop :=
  ∀ p A, Encodes p A → ∀ s t, U.apply A s t = (G.bill p s t : ℂ) / G.N

def branch (f : Column → Column → ℝ) (z : Unit ⊕ Column) : Op Leg :=
  Sum.elim
    (fun _ _u t => (G.V _u t:ℂ) / (Real.sqrt G.N:ℂ))
    (fun i u t => if u = 0 then (f t i:ℂ) / (Real.sqrt G.N:ℂ) else 0) z

theorem coreValue (f : Column → Column → ℝ) (u t : Column) :
    G.branch f (.inl ()) u t = (G.V u t:ℂ) / (Real.sqrt G.N:ℂ) := rfl

theorem resetValue (f : Column → Column → ℝ) (i u t : Column) :
    G.branch f (.inr i) u t = if u = 0 then (f t i:ℂ) / (Real.sqrt G.N:ℂ) else 0 := rfl

theorem take_eq (p : Mark) (A : Op Leg) (h : Encodes p A) (u t : Column) :
    ∑ v, A u v * (G.V v t:ℂ) = (G.takeRow p u t:ℂ) := by
  unfold Encodes at h
  cases he : p u with
  | some a => simp [h,he,takeRow]
  | none => simp [h,he,takeRow]

variable {G}

theorem core_step (h : G.Exact) (f : Column → Column → ℝ)
    (p : Mark) (A : Op Leg) (hp : Encodes p A) (s t : Column) :
    act (G.branch f (.inl ())) A s t = (∑ u, (G.V u s:ℂ) * G.takeRow p u t) / G.N := by
  have he : (Real.sqrt G.N:ℂ)*(Real.sqrt G.N:ℂ) = G.N := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ G.N by exact_mod_cast h.scale.le)
  rw [act,Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [coreValue,conjTranspose_apply,← starRingEnd_apply, map_div₀,
    map_intCast,Complex.conj_ofReal,Matrix.mul_apply,← mul_div_assoc,← Finset.sum_div,
    G.take_eq p A hp]
  rw [mul_div_assoc,div_mul_div_comm,he]

theorem reset_step (h : G.Exact) (f : Column → Column → ℝ)
    (hf : ∀ s t, (G.R s t:ℝ) = ∑ i, f s i * f t i)
    (A : Op Leg) (s t : Column) :
    (∑ i : Column, act (G.branch f (.inr i)) A s t) = A 0 0 * G.R s t / G.N := by
  have he : (Real.sqrt G.N:ℂ)*(Real.sqrt G.N:ℂ) = G.N := by
    exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ G.N by exact_mod_cast h.scale.le)
  have hh : (G.R s t:ℂ) = ∑ i, (f s i:ℂ) * f t i := by exact_mod_cast hf s t
  rw [hh,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [act,resetValue,Matrix.mul_apply,← starRingEnd_apply,apply_ite (starRingEnd ℂ)]
  rw [div_mul_eq_mul_div,div_mul_div_comm,he]
  ring


theorem lift (h : G.Exact) : ∃ U, G.Lift U := by
  obtain ⟨f,hf⟩ := h.good.gram
  have eq (p : Mark) (A : Op Leg) (hp : Encodes p A) (s t : Column) :
      (∑ i, act (G.branch f i) A) s t = (G.bill p s t:ℂ)/G.N := by
    simp only [Matrix.sum_apply,Fintype.sum_sum_type,Fintype.sum_unique,core_step h f p A hp,
      reset_step h f hf A,hp 0 0,← add_div,bill,Int.cast_add,Int.cast_sum,
      Int.cast_mul,apply_ite ((↑) : ℤ → ℂ),Int.cast_zero,ite_mul,one_mul,zero_mul]
  have un : ∑ i, act (G.branch f i) 1 = 1 := by
    ext s t
    rw [eq (fun u => some u) _ (fun _ _ => by simp [Matrix.one_apply])]
    have he : G.bill (fun u => some u) s t = if s=t then G.N else 0 := by
      simpa [bill,takeRow] using h.norm s t
    rw [he,Matrix.one_apply]
    split <;> simp [show (G.N:ℂ) ≠ 0 by exact_mod_cast h.scale.ne']
  let U : Channel Leg := { aux := Unit ⊕ Column, step := G.branch f, unital := un }
  exact ⟨U,fun p A hp s t => eq p A hp s t⟩

end Gate
end Nematic.Quilt
