module

public import Nematic.BatchPost

/-!
# Indexing Cartesian products of packed tables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

/-- All the components of a row must be pulled back by the same map. -/
structure Index (n m : ℕ) where
  source : Fin m → Fin n
  move : ℕ → ℕ
  law : ∀ j : Fin m, ∀ x, limb 16 (move x) j = limb 16 x (source j)

variable {n m : ℕ} (h : Index n m)

def Index.flag (a : Flag n) : Flag m := ⟨h.move a.x, by
  intro i hi
  rw [show limb 16 (h.move a.x) i = _ from h.law ⟨i,hi⟩ a.x]
  exact a.spec _ (h.source ⟨i,hi⟩).isLt⟩

def Index.data (a : Data n) : Data m := ⟨h.move a.x⟩

def Index.edge (z : Edge n) : Edge m :=
  ⟨h.flag z.on,h.data z.a,h.data z.r,h.data z.c⟩

def Index.input (u : Input n) : Input m :=
  ⟨h.data u.size,u.word.map h.edge⟩

variable (i : Fin m)

@[simp] theorem Index.at_flag (a : Flag n) : (h.flag a).atRow i ↔ a.atRow (h.source i) := by
  simp [Flag.atRow,flag,h.law]

@[simp] theorem Index.at_data (a : Data n) : (h.data a).atRow i = a.atRow (h.source i) := by
  simp [Data.atRow,data,h.law]

@[simp] theorem Index.at_edge (z : Edge n) : (h.edge z).part i = z.part (h.source i) := by
  simp [Edge.part,Edge.item,edge]

@[simp] theorem Index.at_read (w : List (Edge n)) :
    read i (w.map h.edge) = read (h.source i) w := by
  induction w <;> simp_all

@[simp] theorem Index.at_input (u : Input n) :
    (h.input u).atRow i = u.atRow (h.source i) := by simp [Input.atRow,input]

def xi (a b : ℕ) (j : Fin (2^(a+b))) : Fin (2^a) :=
  ⟨j % 2^a,Nat.mod_lt _ (by positivity)⟩

def yi (a b : ℕ) (j : Fin (2^(a+b))) : Fin (2^b) :=
  ⟨j / 2^a,by rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add]; exact j.isLt⟩

theorem grid (a b : ℕ) (u v : ℕ)
    (h : ∀ i < 2^a, ∀ j < 2^b, limb 16 u i * limb (16*2^a) v j < 2^16)
    (j : Fin (2^(a+b))) :
    limb 16 (trim 16 (2^a) u * trim (16*2^a) (2^b) v) j =
      limb 16 u (xi a b j) * limb (16*2^a) v (yi a b j) := by
  let f := fun k => limb 16 u (k%2^a) * limb (16*2^a) v (k/2^a)
  have he : trim 16 (2^a) u * trim (16*2^a) (2^b) v = row 16 (2^a*2^b) f := by
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_mul,mod_row,mod_row,← encode_nat,← encode_nat,← encode_nat,outer]
    simp [Radix.encode,f]
  rw [he,← pow_add]
  have hf (k : ℕ) (hk : k < 2^(a+b)) : f k < 2^16 :=
    h _ (xi a b ⟨k,hk⟩).isLt _ (yi a b ⟨k,hk⟩).isLt
  rw [limb_row hf j.isLt]
  rfl

def gridLeft (a b : ℕ) : Index (2^a) (2^(a+b)) where
  source := xi a b
  move u := trim 16 (2^a) u * trim (16*2^a) (2^b) (splash (16*2^a) (2^b) 1)
  law j u := by
    have hw : 0 < 16*2^a := by positivity
    have ht : 1 < 2^(16*2^a) := one_lt_pow₀ (by decide) hw.ne'
    have he (j) (hj : j<2^b) := limb_splash hw ht hj
    rw [grid,he _ (yi a b j).isLt,mul_one]
    intro k hk l hl
    rw [he l hl,mul_one]
    exact Radix.lt ..

def gridRight (a b : ℕ) : Index (2^b) (2^(a+b)) where
  source := yi a b
  move v := trim 16 (2^a) (splash 16 (2^a) 1) *
    trim (16*2^a) (2^b) (widen b 16 (16*2^a) v)
  law j v := by
    have hw : 0 < 16*2^a := by positivity
    have ht : 16 ≤ 16*2^a := Nat.le_mul_of_pos_right _ (by positivity)
    have he (i) (hi : i<2^a) := limb_splash (show 0 < 16 by decide) (show 1 < (2:ℕ)^16 by decide) hi
    rw [grid,he _ (xi a b j).isLt,one_mul,widen_eq hw ht (yi a b j).isLt]
    intro k hk l hl
    rw [he k hk,one_mul,widen_eq hw ht hl]
    exact Radix.lt ..

end Nematic.Batch
