module

public import Nematic.Conservation
public import Nematic.KuboWard

/-!
# Identification of the oscillator-strength moments by commutators
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


open SpinKubo

variable {X : Type} [Fintype X] {S : X → Prop} {m : Table X} {F G H : Op X}
  {n : ℕ} {E : Fin n → ℝ} {a : Op X → Fin n → ℂ}

theorem d_adj (hh : Hᴴ = H) (F : Op X) : (delta H F)ᴴ = -delta H Fᴴ := by
  rw [delta_apply,delta_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hh,neg_sub]

theorem odd_adj (hh : Hᴴ = H) (hf : Fᴴ = F) (j : ℕ) :
    ((delta H ^ (2*j+1)) F)ᴴ = -(delta H ^ (2*j+1)) F := by
  induction j with
  | zero => simp [d_adj hh,hf]
  | succ j ih =>
    rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega,pow_succ',pow_succ' (delta H) (2*j+1)]
    change (delta H (delta H _))ᴴ = -delta H (delta H _)
    rw [d_adj hh,d_adj hh,ih,map_neg,neg_neg,map_neg,map_neg]

theorem number_odd (hr : Rep m) (hf : Fᴴ = F) (hg : Gᴴ = -G) :
    number m F G = 2 * (moment m (Fᴴ*G)).re := by
  have he := congrArg Complex.re (hr.adj (F*G))
  rw [conjTranspose_mul,hf,hg,neg_mul,Complex.conj_re] at he
  rw [show -(G*F) = (-1:ℂ) • (G*F) by simp,moment_smul,neg_one_mul,Complex.neg_re] at he
  rw [number,delta_apply,moment_sub,Complex.sub_re,hf]
  linarith

theorem Modes.act_pow (h : Modes m H S n E a) (k : ℕ)
    (hf : ∀ i < k, (delta H ^ i) F ∈ interior S) (t : Fin n) :
    a ((delta H ^ k) F) t = (E t : ℂ)^k * a F t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (delta H),mul_apply_eq_comp,h.act _ (hf _ (Nat.lt_succ_self k)),
      ih (fun i hi => hf _ (Nat.lt_succ_of_lt hi)),pow_succ',mul_assoc]

theorem Modes.oscillator (h : Modes m H S n E a) (hr : Rep m) (hh : Hᴴ = H)
    (hf : Fᴴ = F) (j : ℕ) (hm : ∀ i < 2*j+1, (delta H ^ i) F ∈ interior S) :
    moments (weight E (a F)) (squares E) j =
      number m F ((delta H ^ (2*j+1)) F) := by
  have h0 : F ∈ interior S := by simpa using hm 0 (by omega)
  rw [number_odd hr hf (odd_adj hh hf _),h.inner F h0,Complex.re_sum,Finset.mul_sum,moments]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.act_pow _ hm,mul_left_comm,Complex.conj_mul',← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [weight,squares,pow_succ (E i) (2*j),pow_mul]
  ring

theorem number_excite (hs : Steady m H S) (hr : Rep m) (hh : Hᴴ = H) (hf : Fᴴ = F)
    (hm : F ∈ interior S) :
    number m F (delta H F) = 2 * (moment m (excitation F H)).re := by
  rw [hs.excite hm,number_odd hr hf (by rw [d_adj hh,hf])]

theorem number_linear {ι κ : Type} (m : Table X) (s : Finset ι) (t : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (F : ι → Op X) (G : κ → Op X) :
    number m (∑ i ∈ s, (f i : ℂ) • F i) (∑ j ∈ t, (g j : ℂ) • G j) =
      ∑ i ∈ s, ∑ j ∈ t, f i * g j * number m (F i) (G j) := by
  rw [number_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [number,map_sum,map_smul,delta_scalar,moment_sum,moment_smul,
    Complex.re_sum,Complex.re_ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Nematic.Response
