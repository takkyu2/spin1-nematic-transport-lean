module

public import Nematic.BatchPair

/-!
# Kernel-checked lower bounds from full arrays of open colour probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix

open Finset
open Diagram (Drawing kernel)

variable {d w p q b r k x : ℕ} {ω : State} {v : ℕ → ℝ} {xs : List ℕ}
  {f : ℕ → ℤ}

theorem to_fin {n : ℕ} (g : Fin n → ℝ) :
    (∑ i ∈ range n, if hi : i < n then g ⟨i,hi⟩ else 0) = ∑ i, g i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem grid_sum (d e : ℕ) (g : Fin (2^(d+e)) → ℝ)
    (u : Fin (2^d) → Fin (2^e) → ℝ)
    (h : ∀ i, g i = u (xi d e i) (yi d e i)) :
    (∑ i, g i) = ∑ j, ∑ i, u i j := by
  simp_rw [h]
  rw [← to_fin,show range (2^(d+e)) = range (2^d*2^e) by rw [pow_add]]
  rw [rectangle]
  rw [← to_fin (fun j => ∑ i, u i j)]
  refine sum_congr rfl fun j hj => ?_
  replace hj := mem_range.mp hj
  rw [dite_eq_left hj,← to_fin]
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  simp only [dite_eq_left (show i+2^d*j < 2^(d+e) by rw [pow_add]; exact fits hi hj),dite_eq_left hi,xi,yi]
  exact congrArg₂ u (Fin.ext (address hi j).1) (Fin.ext (address hi j).2)

theorem pair_tally (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {e : ℕ} {a : Input (2^d)} {c : Input (2^e)}
    (hr : r ≤ 1023) (ha : a.safe.test = true) (hc : c.safe.test = true)
    (h : Stores w p (2^(d+e)) x f) (hp : 0 < p) (hw : b+16*(k+1) ≤ w)
    (z : Ticket (2^(d+e))) (hz : ready b p k (gridPair d e r a c) z = true) :
    tally w b (d+e) (applyRows w b p k x (gridPair d e r a c) z) v =
      ∑ j : Fin (2^e), ∑ i : Fin (2^d),
        (f (i+2^d*(j:ℕ)):ℝ) * kernel ω r (a.atRow i) (c.atRow j) := by
  rw [applyRows_eq ht hs hv h hp hw _ _ hz]
  have he (i : Fin (2^(d+e))) : (f i:ℝ) * Diagram.expect ω ((gridPair d e r a c).atRow i) =
      (f ((xi d e i:ℕ)+2^d*(yi d e i:ℕ)):ℝ) *
      kernel ω r (a.atRow (xi d e i)) (c.atRow (yi d e i)) := by
    rw [gridPair_eq _ hr ha hc,kernel]
    simp [xi,yi,Nat.mod_add_div]
  exact (to_fin (n:=2^(d+e)) (fun i => (f i:ℝ) *
    Diagram.expect ω ((gridPair d e r a c).atRow i))).trans
    (grid_sum d e _ _ he)

theorem stores_matrix (d : ℕ) (h : Room q p w xs) :
    Stores w p (2^(d+d)) (matrix d q w p xs)
      (fun j => Radix.entry q xs (j%2^d) (j/2^d)) := by
  obtain ⟨hp,hw,hq,ht⟩ := h
  rw [matrix,Nat.shiftLeft_eq,one_mul,pow_add,fromRows_eq (hp.trans_le hw) hq]
  exact stores_of_encode hp hw (fun j _ => (entry_le ..).trans_lt (by exact_mod_cast ht))

theorem matrix_sum {m : Fin (2^d) → Fin (2^d) → ℝ}
    (h : ∀ y : Fin (2^d) → ℝ, 0 ≤ ∑ i, ∑ j, y i * y j * m i j) (q : ℕ) (xs : List ℕ) :
    0 ≤ ∑ j : Fin (2^d), ∑ i : Fin (2^d), (Radix.entry q xs i j:ℝ) * m i j := by
  rw [sum_comm]
  induction xs with
  | nil => simp [Radix.entry]
  | cons a xs ih =>
    have he (i j : ℕ) :
        Radix.entry q (a::xs) i j = signed q a i * signed q a j + Radix.entry q xs i j := rfl
    simp only [he,Int.cast_add,Int.cast_mul,add_mul,sum_add_distrib]
    exact add_nonneg (h fun i => signed q a i) ih

def square (w b p q k r d : ℕ) (xs : List ℕ) (a : Input (2^d)) (z : Ticket (2^(d+d))) :=
  applyRows w b p k (matrix d q w p xs) (gridPair d d r a a) z

def squareOK (w b p q k r d : ℕ) (xs : List ℕ) (a : Input (2^d)) (z : Ticket (2^(d+d))) :=
  decide (Room q p w xs ∧ r ≤ 1023 ∧ b+16*(k+1) ≤ w) &&
  a.safe.test && ready b p k (gridPair d d r a a) z

theorem square_spec (ht : TI ω) (hs : PointGroup.Symmetric ω) (hv : Reads ω k v)
    {a : Input (2^d)} {z : Ticket (2^(d+d))}
    (hz : squareOK w b p q k r d xs a z = true) :
    0 ≤ tally w b (d+d) (square w b p q k r d xs a z) v := by
  simp only [squareOK,Bool.and_eq_true,decide_eq_true_eq] at hz
  obtain ⟨⟨⟨hm,hr,hw⟩,ha⟩,hz⟩ := hz
  rw [square,pair_tally ht hs hv hr ha ha (stores_matrix d hm) hm.1 hw z hz]
  have he (i j : Fin (2^d)) : ((i:ℕ)+2^d*(j:ℕ))%2^d = i := (address i.isLt j).1
  have hf (i j : Fin (2^d)) : ((i:ℕ)+2^d*(j:ℕ))/2^d = j := (address i.isLt j).2
  simp only [he,hf]
  exact matrix_sum (Diagram.kernel_nn ht.1 r a.atRow) q xs

end Nematic.Batch
