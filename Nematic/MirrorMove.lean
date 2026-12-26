module

public import Nematic.MirrorStep

/-!
# Commuting a left observable through the energy form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {I R : Type} [Fintype I]

def bracket (H A : M I) := H*A-A*H

theorem bracket_mul (H A B : M I) :
    bracket H (A*B) = bracket H A * B + A * bracket H B := by
  simp only [bracket,sub_mul,mul_sub,Matrix.mul_assoc]
  abel

theorem bracket_comm {A B : M I} (h : Commute A B) : bracket A B = 0 := sub_eq_zero.mpr h.eq

namespace Generator

variable (g : Generator I R)

theorem move (A X Y : M I) :
    g.q X (Aᴴ*Y) - g.q (A*X) Y =
      hs (bracket g.H A * X) Y +
        ∑ i ∈ g.S, g.w i * hs (sandwich (bracket (g.C i) A) X (g.C i)) Y := by
  have he (Z : M I) : hs Z (Aᴴ * Y) = hs (A * Z) Y := (hs_left ..).symm
  simp only [q,he,bracket,sandwich,sub_mul,Matrix.mul_assoc,hs_pos.sub,
    mul_sub,Finset.sum_sub_distrib]
  ring

theorem station (A B X : M I) :
    g.q X (sandwich Aᴴ X Bᴴ) - g.q (sandwich A X B) X =
      gram X (bracket g.H A) B + gram X A (bracket g.H B) +
        ∑ i ∈ g.S, g.w i * (gram X (g.C i*A) (g.C i*B) - gram X (A*g.C i) (B*g.C i)) := by
  have he (Z : M I) : hs Z (sandwich Aᴴ X Bᴴ) = hs (sandwich A Z B) X :=
    (hs_sandwich ..).symm
  simp only [q,he]
  simp only [gram,sandwich,bracket,sub_mul,conjTranspose_sub,conjTranspose_mul,mul_sub,
    Matrix.mul_assoc,hs_pos.sub,Finset.sum_sub_distrib]
  ring

end Generator

end Nematic.RP
