module

public import Nematic.Gradient

/-!
# A volume bound for the energy carried by a sum of probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {D F : Domain} {J : ℝ} {ω : State} {A : Mat} {x y : Cell}

def total (D : Domain) (A : Mat) (F : Domain) := ∑ x ∈ F, localOp D x A
def field (b : BasisOn J ω D) (A : Mat) (F : Domain) := ∑ x ∈ F, channel b A x

theorem total_mem (h : F ⊆ D) (A : Mat) : total D A F ∈ Response.interior (core D) :=
  Submodule.sum_mem _ fun _ hx => interior_local (h hx) _

theorem total_value (b : BasisOn J ω D) (A : Mat) (F : Domain) :
    b.a (total D A F) = field b A F := by
  funext i
  simp only [field,channel,Finset.sum_apply]
  exact map_sum (readout b.good i) _ _

theorem total_adj (ha : Probe A) (D F : Domain) : (total D A F)ᴴ = total D A F := by
  simp only [total,conjTranspose_sum,local_adj _ _ ha.adj]

theorem dot_value (b : BasisOn J ω D) {B : Op (Space D)} (hb : B ∈ Response.interior (core D))
    (G : Op (Space D)) : (moment (rho D ω) (Bᴴ * G)).re = dot (b.a B) (b.a G) := by
  rw [b.good.inner B hb,Complex.re_sum]; rfl

theorem total_power (b : BasisOn J ω D) (ha : Probe A) (hf : F ⊆ D) :
    power b.E (field b A F) =
      (moment (rho D ω) (total D A F * delta (energy D J) (total D A F))).re := by
  have he := dot_value b (total_mem hf A) (delta (energy D J) (total D A F))
  rw [total_adj ha] at he
  rw [he,← total_value]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.good.act _ (total_mem hf A),mul_left_comm,Complex.conj_mul',Complex.re_ofReal_mul,
    ← Complex.ofReal_pow,Complex.ofReal_re]

def current (D : Domain) (J : ℝ) (ω : State) (A : Mat) (x : Cell) (e : Link) (y : Cell) :=
  (moment (rho D ω) (localOp D y A * delta (piece D J e) (localOp D x A))).re

theorem current_missing (D : Domain) (J : ℝ) (ω : State) (A : Mat) (x y : Cell) (e : Link)
    (he : e ∉ links {x}) : current D J ω A x e y = 0 := by
  simp only [touching,Finset.mem_singleton,not_or] at he
  simp [current,delta_apply,(piece_remote D J e x A he.1 he.2).eq,moment]

theorem current_far (hl : Local ω) (ha : Probe A) {e : Link}
    (he : e ∈ links D) (hi : e ∈ links {x}) (hy : y ∉ ({e.1,tip e} : Domain)) :
    current D J ω A x e y = 0 := by
  have hxy : x ≠ y := by
    simp [touching] at hi
    rintro rfl; apply hy
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact hi.imp Eq.symm Eq.symm
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hy
  have h1 := (piece_remote D J e y A (Ne.symm hy.1) (Ne.symm hy.2)).symm
  have h2 := local_pair_comm D y x A A (Ne.symm hxy)
  have hh : Commute (localOp D y A) (delta (piece D J e) (localOp D x A)) :=
    (h1.mul_right h2).sub_right (h2.mul_right h1)
  have hr : Rep (rho D ω) := hl.rep _
  have hs := congrArg Complex.re (hr.adj (localOp D y A * delta (piece D J e) (localOp D x A)))
  rw [conjTranspose_mul,d_adj (piece_adj he J),local_adj _ _ ha.adj,local_adj _ _ ha.adj,
    neg_mul,← hh.eq,show -_ = (-1:ℂ) • (localOp D y A * delta (piece D J e) (localOp D x A))
      by simp,moment_smul,neg_one_mul,Complex.neg_re,Complex.conj_re] at hs
  unfold current
  linarith only [hs]

theorem current_le (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hl : Local ω) (b : BasisOn J ω D)
    (ha : Probe A) {e : Link} (he : e ∈ links D) (hy : y ∈ D) :
    current D J ω A x e y ≤ 6 := by
  let P := localOp D y A
  let Q := delta (piece D J e) (localOp D x A)
  have hr (G) : mass2 (b.a G) ≤ ‖G‖^2 := contracted b.good (hl.rep _)
    (show rho D ω [] = 1 from hl.unit) G
  have he' := dot_value b (interior_local hy A) Q
  rw [local_adj _ _ ha.adj] at he'
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 6)
  change (moment (rho D ω) (P * Q)).re ^ 2 ≤ _
  unfold P
  rw [he']
  apply (dot_schwarz ..).trans
  have hp : mass2 (b.a P) ≤ 1 := (hr P).trans (pow_le_one₀ (norm_nonneg _) (ha.norm D y))
  apply (mul_le_of_le_one_left (mass_nn _) hp).trans
  apply (hr Q).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (ad_bound (piece D J e) (localOp D x A)).trans
  nlinarith only [norm_nonneg (piece D J e),bond_norm ht hu he,ha.norm D x]


theorem power_bound (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J) (hl : Local ω) (b : BasisOn J ω D)
    (ha : Probe A) (hf : F ⊆ D) : power b.E (field b A F) ≤ 48 * F.card := by
  rw [total_power b ha hf]
  have he (x : Cell) (hx : x ∈ F) :
      (moment (rho D ω) (total D A F * delta (energy D J) (localOp D x A))).re ≤ 48 := by
    rw [delta_pieces]
    simp only [total,Matrix.mul_sum,Matrix.sum_mul,moment_sum,Complex.re_sum]
    change (∑ i ∈ links D, ∑ y ∈ F, current D J ω A x i y) ≤ _
    have hs : ({x} : Domain) ⊆ D := Finset.singleton_subset_iff.mpr (hf hx)
    rw [← Finset.sum_subset (links_mono hs) (fun i _ hi =>
      Finset.sum_eq_zero fun y _ => current_missing _ _ _ _ _ y i hi)]
    calc
      _ ≤ ∑ _i ∈ links {x}, (12:ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        let S : Domain := F ∩ {i.1,tip i}
        have hh : ∀ y ∈ F, y ∉ S → current D J ω A x i y = 0 :=
          fun _ hy hn => current_far hl ha (links_mono hs hi) hi
            (fun hz => hn (Finset.mem_inter.mpr ⟨hy,hz⟩))
        rw [← Finset.sum_subset (show S ⊆ F from Finset.inter_subset_left) hh]
        apply (Finset.sum_le_sum (fun y (hy : y ∈ S) =>
          current_le ht hu hl b ha (x:=x) (links_mono hs hi) (hf (Finset.mem_inter.mp hy).1))).trans
        have hc : S.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans
          ((Finset.card_insert_le ..).trans (by simp))
        rw [Finset.sum_const,nsmul_eq_mul]
        linarith only [show (S.card:ℝ) ≤ 2 by exact_mod_cast hc]
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have h4 : (links {x}).card ≤ 4 := by simpa using links_card {x}
        linarith only [show ((links {x}).card:ℝ) ≤ 4 by exact_mod_cast h4]
  rw [show delta (energy D J) (total D A F) = ∑ x ∈ F, delta (energy D J) (localOp D x A)
    from map_sum _ _ _,Matrix.mul_sum,moment_sum,Complex.re_sum]
  exact (Finset.sum_le_sum he).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul,mul_comm])


end Nematic.Velocity
