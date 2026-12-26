module

public import Nematic.DivPair

/-!
# The current moment sequence is precisely the shifted optical one
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open Patch
variable {J : ℝ} {ω : State} {V W : Fields}

theorem current_known (J : ℝ) (S : Mat) (e : Spatial) : Known (current J S e) :=
  (blend_known (flux_known _ _) _).scale _

theorem current_adj (J : ℝ) {S : Mat} (hs : Sᴴ = S) (e : Spatial) (D : Domain)
    {x : Cell} (hx : x ∈ D) : (current J S e D x)ᴴ = current J S e D x := by
  have hf (b : Bool) : (flux J S b D x)ᴴ = -flux J S b D x := by
    rw [flux,hopping,place,d_adj (piece_adj (start_mem hx b) J),local_adj _ _ hs]
  simp [current,blend,hf]

theorem number_i {X : Type} [Fintype X] (m : Table X) (F G : Op X) :
    number m (Complex.I • F) (Complex.I • G) = -number m F G := by
  rw [number,delta_scalar,map_smul,smul_smul,Complex.I_mul_I,moment_smul,
    neg_one_mul,Complex.neg_re]; rfl

theorem number_move {X : Type} [Fintype X] {m : Table X} {H F G : Op X} {S : X → Prop}
    (h : Steady m H S) (hf : F ∈ interior S) (hg : G ∈ interior S) :
    number m (delta H F) G = -number m F (delta H G) := by
  have he := h _ ((interior S).sub_mem (mul_mem hf hg) (mul_mem hg hf))
  apply eq_neg_of_add_eq_zero_left
  rw [number,number,← Complex.add_re,← moment_add]
  have hid : delta (delta H F) G + delta F (delta H G) = delta H (F*G-G*F) := by
    simp only [delta_apply]
    noncomm_ring
  rw [hid,he,Complex.zero_re]

theorem pair_neg {V' W' : Fields} (ω : State) (hw : TI ω) (hv : Known V') (hg : Known W') (f : Cell → ℝ)
    (h : ∀ z, ∀ᶠ D in (atTop : Filter Domain),
      number (rho D ω) (V D z) (W D 0) = -number (rho D ω) (V' D z) (W' D 0)) :
    pairSum ω V W f = -pairSum ω V' W' f := by
  unfold pairSum
  rw [← finsum_neg_distrib]
  apply finsum_congr
  intro z
  rw [← mul_neg]
  apply congrArg
  have hh : Tendsto (fun D => number (rho D ω) (V' D z) (W' D 0)) atTop
    (𝓝 (corr ω V' W' z)) := by
    have he := hv.kernel hg hw z 0
    rw [sub_zero] at he
    exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact (hh.neg.congr' ((h z).mono fun _ he => he.symm)).limUnder_eq

theorem pair_current (hw : TI ω) (J : ℝ) (S : Mat) (e : Spatial) (k : ℕ) :
    pairSum ω (current J S e) (evolved J k (current J S e)) (fun _ => 1) =
      -pairSum ω (divergence (flux J S)) (evolved J k (divergence (flux J S))) (curvature e) := by
  rw [div_evolved,pair_div hw (flux_known _ _) (fun b => (flux_known J S b).evolve J k),
    ← blend_evolved]
  have hg := blend_known (flux_known J S) (axisWeight e)
  apply pair_neg ω hw hg (hg.evolve J k)
  intro z
  exact Eventually.of_forall fun D => by
    simp only [current,evolved,map_smul,number_i]

theorem pair_iter (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (a : C → ℝ) (e : Spatial) (k : ℕ) :
    pairSum ω (divergence (flux J (generator a)))
        (evolved J k (divergence (flux J (generator a)))) (curvature e) =
      -pairSum ω (place (generator a)) (evolved J (k+2) (place (generator a))) (curvature e) := by
  let A := generator a
  apply pair_neg ω h.1 (place_known A) ((place_known A).evolve J (k+2))
  intro z
  filter_upwards [eventually_ge_atTop ({z,0} : Domain), (place_known A).core z,
    ((place_known A).evolve J (k+1)).core 0] with D hd hz h0
  have hs : Steady (rho D ω) (energy D J) (core D) := steady h ht hu (neighborhood D)
  rw [← continuity (hd (show z ∈ ({z,0} : Domain) by simp)),evolved,
    ← continuity (hd (show (0:Cell) ∈ ({z,0} : Domain) by simp)),evolved,
    pow_succ' _ (k+1),pow_succ _ k,mul_apply_eq_comp,mul_apply_eq_comp]
  apply number_move hs hz
  simpa only [evolved,pow_succ (delta _) k,mul_apply_eq_comp] using h0

theorem optical_shift (h : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (a : C → ℝ) (e : Spatial) (j : ℕ) :
    pairSum ω (current J (generator a) e) (evolved J (2*j+1) (current J (generator a) e))
      (fun _ => 1) = optic J ω a e (j+1) := by
  rw [pair_current h.1,pair_iter h ht hu,neg_neg,show 2*j+1+2 = 2*(j+1)+1 by omega]
  exact pair_finset (at_kernel ht hu h.1 (generator a) (j+1)) (short_kernel ht hu h.1 _ _) _

end Nematic.Response
