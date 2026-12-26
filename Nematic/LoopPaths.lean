module

public import Nematic.LoopSlice

/-!
# Trace of a word of crossings and bars as a sum over closed paths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Loops

open Matrix

variable {X : Type} [Fintype X] {E : Bonds X} {n : ℕ}

def chain (w : History E n) : Op X := (List.ofFn fun t => vertex (w t)).prod

def endpoints (w : History E n) (σ τ : Config X) (s : Path X n) :=
  s 0 = σ ∧ s (Fin.last n) = τ ∧ follows w s

omit [Fintype X] in
theorem follows_cons (w : History E (n+1)) (σ : Config X) (s : Path X n) :
    follows w (Fin.cons σ s) ↔ joinOK (w 0) σ (s 0) ∧ follows (fun i => w i.succ) s := by
  simp [follows,Fin.forall_fin_succ,Fin.castSucc_succ]

theorem paths_split {M : Type} [AddCommMonoid M] (f : Path X n → M) :
    (∑ s, f s) = ∑ σ : Config X, ∑ v : Fin n → Config X, f (Fin.cons σ v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Config X)) f,Fintype.sum_prod_type]
  rfl

theorem chain_entry (w : History E n) (σ τ : Config X) :
    chain w σ τ = ∑ s, if endpoints w σ τ s then (1:ℂ) else 0 := by
  induction n generalizing σ with
  | zero =>
    rw [paths_split]
    simp [chain,endpoints,follows,Matrix.one_apply,ite_and]
  | succ n ih =>
    let u : History E n := fun i => w i.succ
    have he (ρ : Config X) (s : Path X n) :
        endpoints w σ τ (Fin.cons ρ s) ↔
          ρ = σ ∧ joinOK (w 0) ρ (s 0) ∧ s (Fin.last n) = τ ∧ follows u s := by
      simp only [endpoints,Fin.cons_zero,Fin.cons_last,follows_cons,u]
      tauto
    rw [chain,List.ofFn_succ,List.prod_cons,Matrix.mul_apply,paths_split]
    change (∑ ρ, vertex (w 0) σ ρ * chain u ρ τ) = _
    simp only [ih u,vertex,of_apply,he,Finset.mul_sum,ite_and,ite_mul,one_mul,zero_mul]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ σ),Finset.sum_eq_single (s 0)]
    · simp [endpoints,ite_and]
    · intro ρ _ h
      simp [endpoints,Ne.symm h]
    simp

def traceWith (A : Op X) (f : Config X → ℂ) := ∑ σ, A σ σ * f σ

theorem chain_trace (w : History E n) (f : Config X → ℂ) :
    traceWith (chain w) f = ∑ c : Loop w → C, f (paint w c 0) := by
  simp only [traceWith,chain_entry,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  trans ∑ s : Path X n, if closed w s then f (s 0) else 0
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (s 0)]
    · simp [endpoints,closed,eq_comm]
    · exact fun σ _ h => ite_eq_right fun he => h he.1.symm
    simp
  rw [← Finset.sum_filter,Finset.sum_subtype (p:=closed w) _ (by simp) (fun s : Path X n => f (s 0))]
  exact (Equiv.sum_comp (colouring w) (fun s => f (s.val 0))).symm

theorem insertion (w : History E n) {q : ℕ} (h : order q) :
    traceWith (chain w) (fun σ => ((observable σ)^q : ℝ)) =
      ↑(oneWeight q * 3^(Fintype.card (Loop w)) * statistic w q) := by
  rw [chain_trace,← count_colours w h,Complex.ofReal_sum]

end Nematic.Loops
