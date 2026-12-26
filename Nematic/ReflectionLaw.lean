module

public import Nematic.RoomPacket

/-!
# Bond reflection positivity for all translation invariant minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


open Mirror Packet

variable {ω : State} {u : ℝ}

def violation (p q : Packet) (n : ℕ) : Table (Room n) →ₗ[ℝ] ℝ :=
  (2:ℝ) • approx n p q - approx n p p - approx n q q

theorem reflect_bound (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω) (p q : Packet) :
    2 * pairing ω p q ≤ pairing ω p p + pairing ω q q := by
  by_contra! hn
  let c := 2 * pairing ω p q - pairing ω p p - pairing ω q q
  have hc : 0 < c := by unfold c; linarith only [hn]
  have he : ∀ᶠ n in atTop, violation p q n (pull (place n) ω) = c := by
    filter_upwards [reads ω p q,reads ω p p,reads ω q q] with n h1 h2 h3
    simp [violation,h1,h2,h3,c]
  have hb : ∀ n ψ, mass ψ = 1 → violation p q n (pureMoments ψ) ≤
      2 * Packet.size p q + Packet.size p p + Packet.size q q := by
    intro n ψ hm
    simp only [violation,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith only [(abs_le.mp (estimate ψ hm p q)).2,
      (abs_le.mp (estimate ψ hm p p)).1,(abs_le.mp (estimate ψ hm q q)).1]
  obtain ⟨ψ,hm,hg,hv⟩ := select ht hu h (violation p q) hc he hb
  let Z : Family Lab := fun n => (cut n).pack (ψ n)
  have hl : Light Z :=
    ⟨1,zero_le_one,Eventually.of_forall fun n => (pack_norm _).symm.le.trans_eq (hm n)⟩
  have hk : Low (gen u) Z := hg.congr (Eventually.of_forall fun n => by
    simp only [Z,room_identity,hm,mul_one,gap])
  have hx := double_near (amplified ht hu) (gen_good ht hu) hl hk
  have hh := Test.reflected hx (square u) (test hx p) (test hx q) (half_pos hc)
  obtain ⟨n,hn,ha⟩ := (hv.and hh).exists
  simp only [violation,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,evaluates] at hn
  unfold Z at ha
  linarith only [hn,ha]

def emptyPacket : Packet where
  α := Unit
  s := ∅
  c := fun _ => 0
  w := fun _ => []
  ok := by simp

theorem reflect_pos (ht : 0 ≤ 1-2*u) (hu : 0 ≤ u) (h : Minimizes (-u) 1 ω) (p : Packet) :
    0 ≤ pairing ω p p := by
  simpa [pairing,emptyPacket] using reflect_bound ht hu h p emptyPacket

end Nematic.RP
