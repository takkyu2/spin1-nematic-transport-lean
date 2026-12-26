module

public import Nematic.GreenWalk

/-!
# An error of at most one integer unit, including rotations and reflections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Spectral

open Finset

namespace Enclosure
def scale : ℕ := 1000000000000

structure Ticket where
  k : ℕ
  lo : Major
  hi : Major

def pass (i j w : ℕ) (t : Ticket) :=
  let δ := (i+j)%2
  check (i,j) δ t.k 1 t.lo w scale && check (i,j) δ t.k (-1) t.hi (-(w:ℤ)-1) scale

def Fits (w : ℕ) (x : Cell) :=
  (w:ℝ) ≤ scale * green (cs x) ∧ scale * green (cs x) ≤ w+1

theorem pass_spec (i j w : ℕ) (t : Ticket) (h : pass i j w t) : Fits w (i,j) := by
  have hs : (0:ℝ) < scale := by norm_num [scale]
  simp only [pass,Bool.and_eq_true] at h
  obtain ⟨hl,hu⟩ := h
  have ha := check_sound _ _ _ _ _ _ _ hl
  have hb := check_sound _ _ _ _ _ _ _ hu
  rw [div_le_iff₀ hs] at ha hb
  push_cast at ha hb
  constructor <;> linarith only [ha,hb]

def Valid (c : ℕ → ℕ → ℕ) (i : ℕ) (t : ℕ → Ticket) :=
  (List.range (i+1)).all fun j => pass i j (c i j) (t j)

def upper (x : Cell) := max x.1.natAbs x.2.natAbs
def lower (x : Cell) := min x.1.natAbs x.2.natAbs
def index (x : Cell) : Cell := (upper x,lower x)

theorem piece_map (n : ℕ) (x : Cell) :
    piece (index x) n = piece x n := by
  have h : ((index x).1+(index x).2).natAbs = (x.1+x.2).natAbs ∧
        ((index x).1-(index x).2).natAbs = (x.1-x.2).natAbs ∨
      ((index x).1+(index x).2).natAbs = (x.1-x.2).natAbs ∧
        ((index x).1-(index x).2).natAbs = (x.1+x.2).natAbs := by
    simp only [index,upper,lower]
    omega
  unfold piece
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  ac_rfl

theorem green_map (x : Cell) : green (cs (index x)) = green (cs x) := by
  have hw (n : ℕ) : weight n (index x) = weight n x := by
    apply mul_right_cancel₀ (show (16:ℝ)^n ≠ 0 by positivity)
    rw [← piece_spec,← piece_spec,piece_map]
  apply tendsto_nhds_unique (green_steps (index x))
  simp only [hw]
  exact green_steps x

theorem valid_spec {c : ℕ → ℕ → ℕ} {n : ℕ} {t : ℕ → ℕ → Ticket}
    (h : ∀ i : Fin n, Valid c i (t i))
    (x : Cell) (hx : upper x < n) : Fits (c (upper x) (lower x)) x := by
  have hr := h ⟨upper x,hx⟩
  have hz : lower x ∈ List.range (upper x+1) :=
    List.mem_range.mpr (by unfold lower upper; omega)
  have hp := pass_spec _ _ _ _ (List.all_eq_true.mp hr _ hz)
  change Fits _ (index x) at hp
  simpa only [Fits,green_map] using hp

end Enclosure
end Nematic.Spectral
