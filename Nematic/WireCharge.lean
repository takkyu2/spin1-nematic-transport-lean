module

public import Nematic.WireRays
public import Nematic.BatchFrame

/-!
# An invariant Gram charge from one relative motion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Diagram.Square

open Finset


open Batch

def kernel8 (ω : State) (k : ℕ) : Form := fun a b => kernel ω k a b / 8

variable {ω : State} {k : ℕ}

theorem positive (ht : TI ω) (k : ℕ) : Positive (kernel8 ω k) := by
  constructor
  · intro a b
    rw [kernel8,kernel8,kernel_symm ht.1]
  intro I _ a x
  simp only [kernel8,← mul_div_assoc,← sum_div]
  exact div_nonneg (kernel_nn ht.1 k a x) (by norm_num)

variable {u : Heights} {X Y : Type} [Fintype X] [Fintype Y]

structure Chart (u : Heights) (X : Type) where
  input : X → Drawing
  ray : X → Ray u

def height (u : Heights) := Fintype.card (Row u)

def pick (u : Heights) (i : ℕ) : Option (Row u) :=
  if h : i < height u then some ((Fintype.equivFin (Row u)).symm ⟨i,h⟩) else none

def castColumn (a : Ray u) (g : G) (i : ℕ) : ℝ :=
  ((pick u i).map (a.column g)).getD (0:ℤ)

theorem columns (a b : Ray u) (g h : G) :
    ∑ i ∈ range (height u), castColumn a g i * castColumn b (comp g h) i =
      (price a b h : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range, ← pair a b g,Int.cast_sum]
  refine Fintype.sum_equiv (Fintype.equivFin (Row u)).symm _ _ fun i => ?_
  have hp : pick u i = some ((Fintype.equivFin (Row u)).symm i) := by
    unfold pick
    split
    · rfl
    · rename_i hi; exact (hi i.isLt).elim
  simp only [castColumn,hp,Option.map_some,Option.getD_some,Int.cast_mul]

def Chart.frame (a : Chart u X) : Batch.Frame :=
  ⟨X × G, inferInstance, fun i => act i.2 (a.input i.1),
    fun z i => castColumn (a.ray i.1) i.2 z⟩

def cost (ω : State) (k : ℕ) (a : Chart u X) (b : Chart u Y) (h : G) :=
  ∑ j, ∑ i, (price (a.ray i) (b.ray j) h : ℝ) *
    kernel ω k (act unit (a.input i)) (act h (b.input j))

theorem charge (ht : TI ω) (hs : PointGroup.Symmetric ω) (a : Chart u X) (b : Chart u Y) :
    amount (kernel8 ω k) (height u) a.frame b.frame = ∑ h, cost ω k a b h := by
  unfold amount cost
  change (∑ z ∈ range (height u), ∑ j : Y × G, ∑ i : X × G,
    castColumn (a.ray i.1) i.2 z * castColumn (b.ray j.1) j.2 z *
      kernel8 ω k (act i.2 (a.input i.1)) (act j.2 (b.input j.1))) = _
  rw [sum_comm,sum_comm (f:=fun h : G => fun j =>
    ∑ i, (price (a.ray i) (b.ray j) h : ℝ) *
      kernel ω k (act unit (a.input i)) (act h (b.input j))),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type (α₁:=X) (α₂:=G)]
  simp_rw [sum_comm (s:=range (height u)) (t:=univ (α:=X))]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [sum_comm (s:=range (height u)) (t:=univ (α:=G))]
  rw [sum_comm]
  have he (g : G) :
      (∑ l, ∑ z ∈ range (height u), castColumn (a.ray i) g z * castColumn (b.ray j) l z *
        kernel8 ω k (act g (a.input i)) (act l (b.input j))) =
      ∑ h, (price (a.ray i) (b.ray j) h : ℝ) *
        kernel ω k (act unit (a.input i)) (act h (b.input j)) / 8 := by
    rw [← Equiv.sum_comp (left g)]
    refine sum_congr rfl fun h _ => ?_
    simp only [left,Equiv.coe_fn_mk,kernel8,reduce ht hs,← sum_mul,columns,mul_div_assoc]
  simp only [he,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  have hc : Fintype.card G = 8 := by decide
  rw [hc]
  norm_num

end Nematic.Diagram.Square
