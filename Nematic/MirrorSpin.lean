module

public import Nematic.MirrorAlgebra
public import Nematic.Algebra

/-!
# Extracting single-site matrix units through a weakly coupled bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


section Finite

variable {V : Type} [Ring V] [Algebra ℝ V]

def channel (u : ℝ) (F : Ind → V) (a : Ind) := (1-u) • F a + u • F a.swap
def link (u : ℝ) (E F : Ind → V) := ∑ a : Ind, E a * channel u F a

structure MatrixBasis (E : Ind → V) : Prop where
  mul : ∀ a b c d, E (a,b) * E (c,d) = if b=c then E (a,d) else 0
  sum : ∑ i, E (i,i) = 1

variable {E F : Ind → V}

theorem channel_pair (u : ℝ) (F : Ind → V) (p q : C) :
    channel u F (p,q) + channel u F (q,p) = F (p,q) + F (q,p) := by
  simp only [channel,Prod.swap_prod_mk,sub_smul,one_smul]
  abel

theorem channel_comm (u : ℝ) (h : ∀ i j, Commute (E i) (F j)) (a b : Ind) :
    Commute (channel u F a) (E b) :=
  ((h _ _).symm.smul_left (1-u)).add_left ((h _ _).symm.smul_left u)

omit [Algebra ℝ V] in
theorem MatrixBasis.symmetric {p q r : C} (h : MatrixBasis E) (hp : p ≠ r) (hq : q ≠ r) (he : p ≠ q) :
    (E (p,r) + E (r,p)) * (E (r,q) + E (q,r)) = E (p,q) := by
  simp [add_mul,mul_add,h.mul,hp,hq.symm,he]

theorem MatrixBasis.frame (h : MatrixBasis E) (hc : ∀ i j, Commute (E i) (F j)) (u : ℝ) (p q k : C) :
    E (k,p) * link u E F * E (q,k) = E (k,k) * channel u F (p,q) := by
  simp only [link,Finset.mul_sum,Finset.sum_mul,← mul_assoc]
  rw [Finset.sum_eq_single (p,q)]
  · rw [mul_assoc (_*_) (channel ..), (channel_comm u hc ..).eq,← mul_assoc,
      h.mul,ite_eq_left rfl,h.mul,ite_eq_left rfl]
  · rintro ⟨a,b⟩ _ hn
    rw [mul_assoc (_*_) (channel ..),(channel_comm u hc ..).eq,← mul_assoc,
      h.mul]
    by_cases ha : p = a
    · subst a
      have hb : b ≠ q := by intro hb; subst b; contradiction
      simp [h.mul,hb]
    simp [ha]
  simp

theorem MatrixBasis.isolate (h : MatrixBasis E) (hc : ∀ i j, Commute (E i) (F j)) (u : ℝ)
    {p q : C} (he : p ≠ q) :
    (∑ k : C, E (k,p) * (link u E F * E (q,q) - E (q,q) * link u E F) * E (q,k)) =
      channel u F (p,q) := by
  have hr (k) : E (k,p) * (link u E F * E (q,q) - E (q,q) * link u E F) * E (q,k) =
      E (k,k) * channel u F (p,q) := by
    rw [mul_sub,← mul_assoc _ (E (q,q)),h.mul,ite_eq_right he,zero_mul,sub_zero,
      ← mul_assoc, mul_assoc _ (E (q,q)),h.mul,ite_eq_left rfl,h.frame hc]
  simp only [hr,← Finset.sum_mul,h.sum,one_mul]

end Finite

end Nematic.RP
