module

public import Nematic.GradientCap
public import Nematic.ProbePower

/-!
# Translation of finite windows in the dual gradient estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Velocity

open NormedSpace
open scoped Matrix.Norms.L2Operator

open Response Patch Matrix


variable {D F G : Domain} {J : ℝ} {ω : State} {A : Mat} {n l : ℕ}

def shift (F : Domain) (x : Cell) := F.map (Equiv.addRight x).toEmbedding

theorem shift_card (F : Domain) (x : Cell) : (shift F x).card = F.card := Finset.card_map _

theorem shift_sum {Y : Type} [AddCommMonoid Y] (F : Domain) (x : Cell) (f : Cell → Y) :
    (∑ z ∈ shift F x, f z) = ∑ y ∈ F, f (y+x) := Finset.sum_map ..

theorem sub_power {E : Fin n → ℝ} (he : ∀ i, 0 ≤ E i) (v w : Fin n → ℂ) :
    power E (v-w) ≤ 2*power E v + 2*power E w := by
  simp only [power,Finset.mul_sum,← Finset.sum_add_distrib,Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v i) (w i)) 2
  have h : ‖v i-w i‖^2 ≤ 2*‖v i‖^2+2*‖w i‖^2 := by
    nlinarith only [hh,sq_nonneg (‖v i‖-‖w i‖)]
  exact (mul_le_mul_of_nonneg_left h (he i)).trans_eq (by ring)

theorem window_dot (b : BasisOn J ω D) (A : Mat) (F : Domain) (f : Fin b.n → ℂ) :
    dot (field b A F) f = ∑ x ∈ F, profile b A f x :=
  map_sum (realDot f) _ _

theorem dot_diff (v w f : Fin n → ℂ) : dot (v-w) f = dot v f - dot w f :=
  map_sub (realDot f) v w

def difference (F : Domain) (x : Cell) (p : Cell → ℝ) := ∑ y ∈ F, (p y - p (y+x))

theorem shift_dot (b : BasisOn J ω D) (A : Mat) (F : Domain) (x : Cell) (f : Fin b.n → ℂ) :
    dot (field b A F - field b A (shift F x)) f = difference F x (profile b A f) := by
  rw [dot_diff,window_dot,window_dot,shift_sum,difference,Finset.sum_sub_distrib]

def track (F : Domain) (a : Bool) (l : ℕ) :=
  (Finset.range l).biUnion fun k => (shift F (k • step a)) ×ˢ {a}

theorem track_step (F : Domain) (a : Bool) {k l : ℕ} (hk : k < l) (p : Cell → ℝ) :
    (∑ x ∈ F, (p (x+k • step a)-p (x+(k+1) • step a))^2) ≤ Grad (track F a l) p := by
  let S := (shift F (k • step a)) ×ˢ ({a} : Finset Bool)
  have he : S ⊆ track F a l := fun e h => Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,h⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun e => (p e.1-p (tip e))^2)
    he (fun _ _ _ => sq_nonneg _))
  unfold S
  rw [Finset.sum_product,shift_sum]
  simp [tip,add_smul,add_assoc]

theorem sum_square {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem step_cost (F : Domain) (a : Bool) (l : ℕ) (p : Cell → ℝ) :
    difference F (l • step a) p ^ 2 ≤ (l:ℝ)^2 * F.card * Grad (track F a l) p := by
  let q (k : ℕ) (x : Cell) := p (x+k • step a)-p (x+(k+1) • step a)
  have he : difference F (l • step a) p = ∑ k ∈ Finset.range l, ∑ x ∈ F, q k x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simpa [q] using (Finset.sum_range_sub' (fun n => p (x+n • step a)) l).symm
  rw [he]
  apply (sum_square ..).trans
  rw [Finset.card_range]
  have hh (k) (hk : k ∈ Finset.range l) :
      (∑ x ∈ F, q k x)^2 ≤ F.card * Grad (track F a l) p :=
    (sum_square ..).trans (mul_le_mul_of_nonneg_left (track_step F a (Finset.mem_range.mp hk) p)
      (by positivity))
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh) (by positivity : (0:ℝ) ≤ l)).trans_eq
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  ring

theorem root_cost {m ε a k : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hk : 0 ≤ k)
    (he : a * ε ≤ 1/4) (h : m^2 ≤ a^2*k*(192*k+ε*m)) : m ≤ 14*a*k := by
  have hl : m^2 ≤ 192*(a*k)^2 + 1/4*(a*k)*m := by
    linarith only [h,mul_le_mul_of_nonneg_right he (show 0 ≤ a*k*m by positivity)]
  by_contra! hs
  have hp : 0 < m := lt_of_le_of_lt (by positivity) hs
  nlinarith only [hl,mul_lt_mul_of_pos_right hs hp,
    mul_le_mul_of_nonneg_right hs.le (show 0 ≤ a*k by positivity)]

theorem translate (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (ha : Probe A) (F : Domain) (a : Bool) (l : ℕ) :
    ∀ᶠ D in (atTop : Filter Domain), ∀ b : BasisOn J ω D,
      mass2 (field b A F - field b A (shift F (l • step a))) ≤ 14 * l * F.card := by
  let ε := 1/(4*((l:ℝ)+1))
  filter_upwards [gradient hm ht hu ha (track F a l) ε (by unfold ε; positivity),
    eventually_ge_atTop F,eventually_ge_atTop (shift F (l • step a))] with D hg hf hs b
  let v := field b A F - field b A (shift F (l • step a))
  have he := (sub_power b.good.nonneg (field b A F) (field b A (shift F (l • step a)))).trans
    (add_le_add (mul_le_mul_of_nonneg_left (power_bound ht hu hm.1.1 b ha hf) zero_le_two)
      (mul_le_mul_of_nonneg_left (power_bound ht hu hm.1.1 b ha hs) zero_le_two))
  rw [shift_card] at he
  have hh : power b.E v ≤ 192 * F.card := he.trans_eq (by ring)
  refine root_cost (ε:=ε) (mass_nn _) (by positivity) (by positivity) ?_ ?_
  · unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  change mass2 v ^ 2 ≤ _
  rw [← dot_self v]
  conv_lhs => unfold v; rw [shift_dot]
  apply (step_cost ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [dot_self] using (hg b v).trans (add_le_add_left hh (ε*mass2 v))

end Nematic.Velocity
