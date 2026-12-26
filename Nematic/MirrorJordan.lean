module

public import Nematic.MirrorGap

/-!
# Positive and negative parts of a small perturbation of the reflected wave
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.RP

open Matrix
open scoped ComplexOrder MatrixOrder


variable {I : Type} [Fintype I] {X Y : M I}

/-- A positive decomposition with orthogonal parts. With small overlap the
first positive part is close to X, irrespective of the matrix size. -/
theorem split (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    ∃ P Q : M I, P.PosSemidef ∧ Q.PosSemidef ∧ P*Q=0 ∧ P-Q=X-Y ∧
      P-X=Q-Y ∧ hs (P-X) (P-X) ≤ hs X Y := by
  let P := (X-Y)⁺
  let Q := (X-Y)⁻
  have hp : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
  have hq : Q.PosSemidef := nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)
  have ho : P * Q = 0 := CFC.posPart_mul_negPart _
  have he : P-Q=X-Y := CFC.posPart_sub_negPart _ (show (X-Y)ᴴ=X-Y by
    rw [conjTranspose_sub,hx.isHermitian.eq,hy.isHermitian.eq])
  have hd : P-X = Q-Y := by rw [← sub_eq_sub_iff_sub_eq_sub] at he; exact he
  refine ⟨P,Q,hp,hq,ho,he,hd,?_⟩
  have ha : hs P Q = 0 := by simp [hs,hq.isHermitian.eq,ho]
  conv_lhs => rhs; rw [hd]
  rw [hs_pos.sub,hs_pos.sub',hs_pos.sub',ha]
  linarith only [hs_pos_pair hp hy,hs_pos_pair hx hq]

theorem transport_error (X Y P Q A : M I) (hd : P-X=Q-Y) :
    hs (sandwich A Y A) X - hs (sandwich A Q A) P =
      hs (sandwich A (X-P) A) X + hs (sandwich A Q A) (X-P) := by
  have he : X-P = Y-Q := by rw [← neg_sub,hd,neg_sub]
  conv => rhs; lhs; lhs; arg 2; rw [he]
  simp only [sandwich,mul_sub,sub_mul,hs_pos.sub,hs_pos.sub']
  ring

def change (X Y : M I) (t : ℝ) := X - t • Y

theorem split_scaled (hx : X.PosSemidef) (hy : Y.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ∃ P Q : M I, P.PosSemidef ∧ Q.PosSemidef ∧ P*Q=0 ∧ P-Q=change X Y t ∧
      P-X=Q-t • Y ∧ hs (X-P) (X-P) ≤ t*hs X Y := by
  have hz : (t • Y).PosSemidef := nonneg_iff_posSemidef.mp (smul_nonneg ht hy.nonneg)
  obtain ⟨P,Q,hp,hq,ho,he,hd,hl⟩ := split hx hz
  rw [hs_pos.scale'] at hl
  refine ⟨P,Q,hp,hq,ho,he,hd,?_⟩
  rw [hs_pos.diff,hs_pos.sym X P,add_comm (hs X X)]
  rwa [hs_pos.diff] at hl

end Nematic.RP
