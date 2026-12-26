module

public import Nematic.BatchPack

/-!
# Decoding integer keys without a normal form assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Batch

open Radix
open Diagram

variable {d w k : ℕ}

def letters : ℕ → ℕ → Wires
  | 0, _ => []
  | j+1, x => letter (x % 65536) ++ letters j (x/65536)

def decode (k x : ℕ) : Drawing := ⟨x%65536,letters k (x/65536)⟩

@[simp] theorem letters_zero : letters k 0 = [] := by induction k <;> simp_all [letters,letter]

variable (i : Fin (2^d)) (v : List (Edge (2^d)))

theorem read_codes (hw : 16*(k+1) ≤ w) (hv : v.length ≤ k)
    (h : ∀ z ∈ v, z.ok.atRow i) :
    letters k (limb w (gather w d (v.map Edge.code)) i) = read i v := by
  induction v generalizing k with
  | nil => simp [gather,limb]
  | cons z v ih =>
    cases k with
    | zero => simp at hv
    | succ k =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hv
      simp only [List.forall_mem_cons] at h
      have ht : limb 16 z.code i < 65536 := Radix.lt ..
      obtain ⟨hu,hf⟩ := address ht (limb w (gather w d (v.map Edge.code)) i)
      rw [List.map_cons,gather_eq (by omega) _ _ (by rw [List.length_map]; omega),letters,
        hu,hf,Edge.letter_eq i z h.1,ih (by omega) hv h.2,read_cons]

def key (w k : ℕ) (a : Data (2^d)) (v : List (Edge (2^d))) :=
  gather w d (low 15 (2^d) a.x :: ((v.take k).map Edge.code))

def accepted (k : ℕ) (v : List (Edge (2^d))) :=
  (every Edge.ok (v.take k)).both (every (fun z => z.on.inv) (v.drop k))

theorem read_inactive (h : ∀ z ∈ v, ¬z.on.atRow i) : read i v = [] := by
  induction v with
  | nil => rfl
  | cons z v ih =>
    simp only [List.forall_mem_cons] at h
    simp [Edge.part,h.1,ih h.2]

theorem key_eq (a : Data (2^d)) (hw : 16*(k+1) ≤ w) (h : (accepted k v).atRow i) :
    decode k (limb w (key w k a v) i) = ⟨a.atRow i, read i v⟩ := by
  simp only [accepted,Flag.at_both,at_every,Flag.at_inv] at h
  have hd := read_inactive i _ h.2
  have hs := read_codes i _ hw (List.length_take_le k v) h.1
  have he : read i (v.take k) = read i v := by
    conv_rhs => rw [← List.take_append_drop k v,read_append,hd,List.append_nil]
  have ht : limb 16 (low 15 (2^d) a.x) i < 65536 := Radix.lt ..
  obtain ⟨hu,hf⟩ := address ht (limb w (gather w d ((v.take k).map Edge.code)) i)
  rw [decode,key,gather_eq (by omega) _ _ (by rw [List.length_map,List.length_take]; omega),
    hu,hf,hs,he,Data.at_low a i.isLt]

theorem key_lt (a : Data (2^d)) (hw : 16*(k+1) ≤ w) :
    limb w (key w k a v) i < 2^(16*(k+1)) := by
  have hlen : 16*(low 15 (2^d) a.x :: (v.take k).map Edge.code).length ≤ 16*(k+1) := by
    rw [List.length_cons,List.length_map,List.length_take]
    omega
  exact (gather_lt (by omega) _ (hlen.trans hw) i).trans_le (Nat.pow_le_pow_right (by decide) hlen)

/-- The upper half of the count word is reserved for other linear functionals. -/
def Reads (ω : State) (k : ℕ) (f : ℕ → ℝ) :=
  ∀ x, x%65536 < 32768 → f x = expect ω (decode k x)

theorem Reads.key {ω : State} {f : ℕ → ℝ} (hf : Reads ω k f)
    (a : Data (2^d)) (hw : 16*(k+1) ≤ w) (h : (accepted k v).atRow i) :
    f (limb w (key w k a v) i) = value ω (a.atRow i) (read i v) := by
  have he := key_eq i v a hw h
  have hl := congrArg Drawing.n he
  rw [hf _ ((show _ = a.atRow i from hl).trans_lt (a.bound i)),he]
  rfl

end Nematic.Batch
