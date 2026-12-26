module

public import Nematic.WindowWords
public import Nematic.LoopRotation
public import Nematic.OrderRotation

/-!
# The full-volume mean converges to the central order observable
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


open OrderMean

variable {U : Ultrafilter ℕ} {J K : ℝ} {ω : State} {L : ℕ → ℕ}

theorem pass_limit (hu : Expands U) {a b : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {v : ℝ}
    (ha : ∀ M, ∀ᶠ n in atTop, dist (f M n) (a n) ≤ 4 * err J K M)
    (hf : ∀ M, Tendsto (f M) atTop (𝓝 (b M)))
    (hb : Tendsto b (U : Filter ℕ) (𝓝 v)) : Tendsto a atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/3 := by positivity
  obtain ⟨M,hM,hb'⟩ := (((err_limit J K).mono_left hu |>.eventually (gt_mem_nhds hp)).and
    (Metric.tendsto_nhds.mp hb _ hp)).exists
  filter_upwards [ha M,Metric.tendsto_nhds.mp (hf M) _ hp] with n hn hn'
  change 4 * err J K M < ε/3 at hM
  linarith only [hn,hn',hM,hb',dist_comm (f M n) (a n),
    dist_triangle (a n) (f M n) (b M),dist_triangle (a n) (b M) v]

theorem sample_limit (M : ℕ) {a : ℕ → Cell → ℝ} {b : Cell → ℝ}
    (h : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => sample M (a n)) atTop (𝓝 (sample M b)) := by
  simp only [sample,block,smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun j _ =>
    (h _).const_mul _).const_mul _

theorem mixed_limit (hu : Expands U) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hj : 0 ≤ -J)
    (hl : Tendsto L atTop atTop) (he : ∀ n, Even (L n+3))
    {m : ∀ n, Table (Site (L n))} (hm : ∀ n, Ground J K (torus (L n)).edges (m n))
    (hw : Tendsto (fun n w => m n (relabel (project (L n)) w)) atTop (𝓝 ω))
    (w : Word Cell) (q : ℕ) :
    Tendsto (fun n => mixed (m n) (relabel (project (L n)) w) q) atTop
      (𝓝 (joint U ω w (List.replicate q (0,0))).re) := by
  have ho : Local ω := bulk_local (J:=J) (K:=K) ⟨L,hl,he,m,hm,hw⟩
  induction q generalizing w with
  | zero =>
    simp only [mixed_zero (show Rep (m _) from ensemble_family (hm _).1),
      List.replicate_zero,joint]
    exact Complex.continuous_re.continuousAt.tendsto.comp (tendsto_pi_nhds.mp hw w)
  | succ q ih =>
    rw [List.replicate_succ]
    refine pass_limit (J:=J) (K:=K) hu (f:=fun M n => sample M
      (fun x => mixed (m n) (relabel (project (L n)) (w ++ [(x,0,0)])) q))
      ?_ ?_ ((coherent ho U w (0,0) _).re)
    · intro M
      filter_upwards [hl.eventually (eventually_ge_atTop M)] with n hn
      simp only [relabel_append,relabel_cons,relabel_nil]
      exact many_bound (he n) hk ht hj (hm n) hn _ q
    · exact fun M => sample_limit M fun x => ih (w ++ [(x,0,0)])

end Nematic.Loops
