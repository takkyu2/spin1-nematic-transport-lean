module

public import Nematic.BondMoment
public import Nematic.TestCost
public import Nematic.Factor

/-!
# A gradient bound without inversion of the torus Laplacian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {J K : ℝ} {L : ℕ} {m : Table (Site L)} {A : Mat}

theorem no_profit (hL : Even (L+3)) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (ha : ∀ i j, (A i j).im = 0)
    (D : Instrument (Site L)) : D.profit J K (torus L).edges m A ≤ 0 := by
  have hr : Rep m := ensemble_family hm.1
  have h (b : Bool) := gaussian hL ht hu (hr.after (D.k b)) ha (D.v b)
  rw [Instrument.profit,income_eq,income_eq,sub_nonpos]
  refine (add_le_add (h true) (h false)).trans_eq ?_
  rw [← mul_add,← Complex.add_re,D.weight hr,ensemble_empty hm.1,Complex.one_re,mul_one,
    box_value hm]

theorem gap_excitation {X : Type} [Fintype X] {E : Bonds X} {g : Table X}
    (he : Simple E) (hg : Ground J K E g) (F : Op X) :
    (moment g (excitation F (hamiltonian J K E))).re = form g (gapOp J K E g) F F := by
  have hr := hg.right he (Fᴴ * F)
  have hl := hg.left he (Fᴴ * F)
  simp only [gapOp,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,
    moment_add,moment_smul] at hr hl
  unfold excitation form gapOp
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,
    moment_sub,moment_add,moment_smul,eq_neg_of_add_eq_zero_left hr,eq_neg_of_add_eq_zero_left hl]
  congr 1
  ring

theorem torus_first (hL : Even (L+3)) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (ha : ∀ i j, (A i j).im = 0)
    (v : Site L → ℝ) (F : Op (Site L)) :
    let E := (torus L).edges
    let B := source E A v
    K * ((moment m (Fᴴ * B + B * F)).re - rSize A * dirichlet E v / 2) ≤
      form m (gapOp J K E m) F F := by
  let R := Weak.responseRate K m F (hamiltonian J K (torus L).edges)
    (source (torus L).edges A v) (rSize A * dirichlet (torus L).edges v)
  have hp (t : ℝ) (ht' : t ≠ 0) : 0 ≤ R t := by
    have hh := no_profit hL ht hu hm ha (Weak.instrument ((t:ℂ) • F) (fun x => 2*t*v x))
    rw [Weak.profit_rate (ensemble_family hm.1) (simple_torus L),neg_mul,neg_nonpos] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)
  have hc : Continuous R := Weak.rate_cont ..
  have hh := ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    (show ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 ≤ R t from
      eventually_mem_nhdsWithin.mono fun t ht' => hp t ht')
  unfold R at hh
  rw [Weak.rate_zero,ensemble_empty hm.1,Complex.one_re,mul_one,
    gap_excitation (simple_torus L) hm] at hh
  exact sub_nonneg.mp hh

def P : Mat := single 0 0 1
def profile {X : Type} [Fintype X] (m : Table X) (F : Op X) (x : X) :=
  (moment m (unitOp x (0,0) * F)).re

theorem torus_gradient (hL : Even (L+3)) (hk : 0 < K) (ht : 0 ≤ K+2*J) (hu : 0 ≤ -J)
    (hm : Ground J K (torus L).edges m) (F : Op (Site L)) :
    K * dirichlet (torus L).edges (profile m F) ≤
      form m (gapOp J K (torus L).edges m) F F := by
  have hi (i j) : (P i j).im = 0 := by simp [P,single_apply]; split <;> simp
  have hs : rSize P = 1 := by
    norm_num [P,rSize,Fintype.sum_prod_type,C,Fin.sum_univ_three,single_apply]
  let v := profile m F
  let E := (torus L).edges
  let B := source E P v
  have hr : Rep m := ensemble_family hm.1
  have ha := hr.adj (B*F)
  rw [Matrix.conjTranspose_mul,show Bᴴ = B from source_herm E v (by simp [P])] at ha
  have he : (moment m (B * F)).re = dirichlet E v := by
    simp only [B,source,P,put_single,one_smul,Finset.sum_mul,smul_mul_assoc,sub_mul,
      moment_sum,moment_smul,moment_sub,Complex.re_sum,Complex.re_ofReal_mul,Complex.sub_re,
      v,profile,dirichlet,sq]
  have h := torus_first hL ht hu hm hi v F
  change K * ((moment m (Fᴴ * B + B * F)).re - rSize P * dirichlet E v / 2) ≤ _ at h
  rw [moment_add,ha,Complex.add_re,Complex.conj_re,he,hs] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hk.le) h
  have hn : 0 ≤ dirichlet E v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change dirichlet E v ≤ _
  linarith

end Nematic.Loops
