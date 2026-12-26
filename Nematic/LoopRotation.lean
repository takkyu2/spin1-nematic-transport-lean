module

public import Nematic.LoopSum
public import Nematic.Rotation

/-!
# Exact rotation symmetry for the cooling prescription
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix


variable {X : Type} [Fintype X] {H V : Op X} {E : Bonds X} {R : RMat}

theorem act_high_re (h : H.IsHermitian) (hv : IsGate V) (hf : act V H = H) (A : Op X) :
    (moment (high h) (act V A)).re = (moment (high h) A).re := by
  have hp (n : ℕ) : act V (H^n) = H^n := by
    induction n with
    | zero => simp [hv.one]
    | succ n ih => rw [pow_succ,hv.act_mul,ih,hf]
  have he (n : ℕ) : (act V A * H^n).trace = (A * H^n).trace := by
    calc
      _ = (act V (A * H^n)).trace := by rw [hv.act_mul,hp]
      _ = (A * H^n).trace := by rw [act,trace_mul_comm,← Matrix.mul_assoc,hv.rev,one_mul]
  refine tendsto_nhds_unique (thermal_limit h (act V A)) ((thermal_limit h A).congr ?_)
  intro β
  congr 1
  exact (thermal_series h A β).unique (by simpa only [he] using thermal_series h (act V A) β)

theorem act_high (h : H.IsHermitian) (hv : IsGate V) (hf : act V H = H) (A : Op X) :
    moment (high h) (act V A) = moment (high h) A := by
  refine Complex.ext (act_high_re h hv hf A) ?_
  have hh := act_high_re h hv hf (Complex.I • A)
  simpa [act_smul,moment_smul] using hh

theorem act_pairing (hr : Frame R) (hv : IsGate V)
    (ha : ∀ i a, act V (unitOp i a) = put i (blade R a))
    (x y : X) (g : Ind → Ind) (hg : ∀ a i, entry R (g a) i = entry R a (g i))
    (hi : Function.Involutive g) :
    act V (∑ a, unitOp x a * unitOp y (g a)) =
      ∑ a, unitOp x a * unitOp y (g a) := by
  ext σ τ : 1
  simp only [act_sum,hv.act_mul,ha,put,blade,of_apply,Finset.sum_mul,smul_mul_assoc,
    Finset.mul_sum,mul_smul_comm,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← contract_two hr (fun i j => (unitOp x i * unitOp y j) σ τ) g hg hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem act_drive (h : Simple E) (hr : Frame R) (hv : IsGate V)
    (ha : ∀ i a, act V (unitOp i a) = put i (blade R a))
    (J K : ℝ) : act V (drive J K E) = drive J K E := by
  simp only [drive,act_sum,act_smul]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rcases e with ⟨e,_|_⟩
  · rw [vertex_bar h]
    simpa only [pairOp,Fintype.sum_prod_type,id_eq] using
      act_pairing hr hv ha e.val.1 e.val.2 id (fun _ _ => rfl) (fun _ => rfl)
  · rw [vertex_exchange h]
    simpa only [swapOp,Fintype.sum_prod_type,Prod.swap_prod_mk] using
      act_pairing hr hv ha e.val.1 e.val.2 Prod.swap
        (by intro a i; simp [entry,mul_comm]) (fun _ => rfl)

theorem cold_turn (h : Simple E) (hr : Frame R) (J K : ℝ) :
    turn R (cold h J K) = cold h J K := by
  obtain ⟨V,hv,ha⟩ := hr.pack X
  have hw : Rep (cold h J K) := ensemble_family (high_normal _)
  funext w
  have he := turn_act hv ha (cold h J K) w
  rw [funext hw.word,show moment (cold h J K) (act V (wordOp w)) =
      moment (cold h J K) (wordOp w) from act_high _ hv (act_drive h hr hv ha J K) _,hw.word] at he
  exact he

end Nematic.Loops
