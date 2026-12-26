module

public import Nematic.EigenTrace

/-!
# The full ground projection at fixed finite volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {X : Type} [Fintype X] {H : Op X}

def peak (h : H.IsHermitian) := Finset.univ.sup' Finset.univ_nonempty (level h)
def topWeight (h : H.IsHermitian) (i : Config X) : ℝ := if level h i = peak h then 1 else 0

theorem level_le (h : H.IsHermitian) (i : Config X) : level h i ≤ peak h :=
  Finset.le_sup' (level h) (Finset.mem_univ i)

theorem weight_nonneg (h : H.IsHermitian) (i : Config X) : 0 ≤ topWeight h i := by
  unfold topWeight; split <;> norm_num

theorem weight_sum (h : H.IsHermitian) : 0 < ∑ i, topWeight h i := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (level h)
  apply Finset.sum_pos' (fun i _ => weight_nonneg h i)
  exact ⟨i,hi,by simp [topWeight,peak,he]⟩

def spectralSum (h : H.IsHermitian) (f : Config X → ℝ) (A : Op X) :=
  ∑ i, (f i : ℂ) * ev (vec h i) A

def high (h : H.IsHermitian) : Table X :=
  (∑ i, topWeight h i)⁻¹ • ∑ i, topWeight h i • pureMoments (vec h i)

theorem high_eval (h : H.IsHermitian) (w : Word X) :
    high h w = spectralSum h (topWeight h) (wordOp w) / ↑(∑ i, topWeight h i) := by
  simp only [high,Pi.smul_apply,Finset.sum_apply,Complex.real_smul,Complex.ofReal_inv,
    spectralSum,pureMoments,div_eq_inv_mul]

theorem high_normal (h : H.IsHermitian) : high h ∈ ensembles X := by
  have hp := weight_sum h
  apply Rep.normal
  · exact (Rep.sum (fun i => (rep_pure _).scale (weight_nonneg h i))).scale (by positivity)
  rw [high_eval,wordOp_nil]
  simp only [spectralSum,ev_one,vec_unit,Complex.ofReal_one,mul_one,← Complex.ofReal_sum]
  exact div_self (by exact_mod_cast hp.ne')

theorem high_moment (h : H.IsHermitian) (A : Op X) :
    moment (high h) A = spectralSum h (topWeight h) A / ↑(∑ i, topWeight h i) := by
  have hh {w : Word X} :
      high h w = (∑ i, (topWeight h i : ℂ) * pureMoments (vec h i) w) / ↑(∑ i, topWeight h i) :=
    high_eval h w
  unfold spectralSum
  simp only [← moment_pure,moment,hh,mul_div_assoc',← Finset.sum_div]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (f:=fun i σ => ∑ τ, (topWeight h i:ℂ) *
    (A σ τ * pureMoments (vec h i) (matrixWord σ τ)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem high_val (h : H.IsHermitian) : moment (high h) H = (peak h:ℂ) := by
  have he (i) : (topWeight h i:ℂ) * ev (vec h i) H = (peak h:ℂ) * topWeight h i := by
    rw [ev_action,topWeight]
    split <;> simp_all
  rw [high_moment,spectralSum]
  simp only [he,← Finset.mul_sum,← Complex.ofReal_sum]
  exact mul_div_cancel_right₀ _ (by exact_mod_cast (weight_sum h).ne')

variable {E : Bonds X} {J K : ℝ}

theorem drive_hermitian (h : Simple E) (J K : ℝ) : (drive J K E).IsHermitian := by
  rw [drive_eq h]
  exact (hamiltonian_hermitian J K h).neg.sub (by simp [IsHermitian])

def cold (h : Simple E) (J K : ℝ) := high (drive_hermitian h J K)

theorem score_drive (h : Simple E) (J K : ℝ) {m : Table X} (hm : m ∈ ensembles X) :
    (moment m (drive J K E)).re = score J K E m - E.card * K := by
  have hr : Rep m := ensemble_family hm
  rw [drive_eq h,moment_sub,show -hamiltonian J K E = (-1:ℂ) • hamiltonian J K E by simp,
    moment_smul,moment_smul,moment_smul,moment_one hr,ensemble_empty hm,score_eq J K h m hr]
  simp

theorem cold_ground (h : Simple E) (J K : ℝ) : Ground J K E (cold h J K) := by
  let d := drive_hermitian h J K
  have hn := high_normal d
  refine ⟨hn,?_⟩
  have he := score_drive h J K hn
  rw [high_val d,Complex.ofReal_re] at he
  obtain ⟨ψ,hψ,hg⟩ := exists_ground J K E
  have ht := rayleigh d _ (level_le d) ψ
  rw [← moment_pure,score_drive h _ _ hg.1,hψ,mul_one] at ht
  intro m hm
  exact (hg.2 m hm).trans (by unfold cold; linarith)

end Nematic.Loops
