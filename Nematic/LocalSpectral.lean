module

public import Nematic.Compression
public import Nematic.BondMoment

/-!
# Compression from stationarity and the susceptibility inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace


variable {X : Type} [Fintype X] {J : ℝ} {S : X → Prop} {p : X ↪ Cell} {ω : State}
  {G : Bonds X} {F D H : Op X} {m : Table X} {n : ℕ} {E : Fin n → ℝ} {a : Op X → Fin n → ℂ}

theorem adj_mem (hf : F ∈ interior S) : Fᴴ ∈ interior S := by
  intro x hx i
  have he := congrArg Matrix.conjTranspose (hf x hx i.swap).eq
  simp only [conjTranspose_mul,unitOp_adj,Prod.swap_swap] at he
  exact he.symm

theorem mul_mem (hf : F ∈ interior S) (hd : D ∈ interior S) : F*D ∈ interior S :=
  fun x hx i => (hf x hx i).mul_left (hd x hx i)

theorem smear_mem {f : X → ℝ} (hf : ∀ x, ¬S x → f x = 0) (A : Mat) :
    smear f A ∈ interior S :=
  fun x hx => smear_local (hf x hx) A

def Steady (m : Table X) (H : Op X) (S : X → Prop) :=
  ∀ F ∈ interior S, moment m (delta H F) = 0

theorem steady (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p G S) : Steady (pull p ω) (hamiltonian J 1 G) S := by
  intro F hF
  have hi := Stencil.stationary hm ht hu he (Complex.I • F)
    ((interior S).smul_mem Complex.I hF)
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_sub,moment_smul,Complex.I_mul_re,
    neg_eq_zero] at hi
  exact Complex.ext (Stencil.stationary hm ht hu he F hF) hi

theorem Steady.move (hs : Steady m H S) (hh : Hᴴ = H)
    (hf : F ∈ interior S) (hd : D ∈ interior S) :
    moment m (Fᴴ*delta H D) = moment m ((delta H F)ᴴ*D) := by
  have he := hs _ (mul_mem (adj_mem hf) hd)
  simp only [delta_apply,conjTranspose_sub,conjTranspose_mul,hh,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_assoc,moment_sub] at he ⊢
  linear_combination he

theorem Steady.excite (hs : Steady m H S) (hf : F ∈ interior S) :
    moment m (excitation F H) = moment m (Fᴴ * delta H F) := by
  have he := hs _ (mul_mem (adj_mem hf) hf)
  simp only [excitation,delta_apply,Matrix.mul_sub,Matrix.mul_assoc,moment_sub,moment_smul,
    moment_add] at he ⊢
  linear_combination -he / 2

theorem positive (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p G S) (hf : F ∈ interior S) :
    0 ≤ (moment (pull p ω) (Fᴴ*delta (hamiltonian J 1 G) F)).re := by
  rw [← (steady hm ht hu he).excite hf]
  have h := hm.first_moment ht hu (A:=0) (by simp) he (fun _ => 0) F
    (fun x hx => ⟨rfl,hf x hx⟩)
  simpa [source,dirichlet,moment] using h

theorem modes (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p G S) :
    ∃ n E a, Modes (pull p ω) (hamiltonian J 1 G) S n E a := by
  apply modes_of_form (hm.1.1.rep p)
  · exact fun _ hF _ hD =>
      (steady hm ht hu he).move (hamiltonian_hermitian J 1 he.simple) hF hD
  exact fun _ hF => positive hm ht hu he hF

theorem Modes.energy (h : Modes m H S n E a) (hs : Steady m H S) (hf : F ∈ interior S) :
    (moment m (excitation F H)).re = ∑ i, E i * ‖a F i‖^2 := by
  rw [hs.excite hf,h.inner F hf,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [h.act F hf,mul_left_comm,Complex.conj_mul',Complex.re_ofReal_mul]
    rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem Modes.susceptibility (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p G S)
    (h : Modes (pull p ω) (hamiltonian J 1 G) S n E a)
    {A : Mat} (hr : ∀ i j, (A i j).im = 0) (ha : Aᴴ = A)
    (v : X → ℝ) (hv : ∀ x, ¬S x → v x = 0) (b : source G A v ∈ interior S)
    (f : Fin n → ℂ) :
    2 * (∑ i, (conj (a (source G A v) i) * f i).re) - rSize A * dirichlet G v / 2 ≤
      ∑ i, E i * ‖f i‖^2 := by
  obtain ⟨F,hF,rfl⟩ := h.full f
  have hl := hm.first_moment ht hu hr he v F (fun x hx => ⟨hv x hx,hF x hx⟩)
  have hμ := hm.1.1.rep p
  let B := source G A v
  have hb : Bᴴ = B := source_herm G v ha
  have heq : (moment (pull p ω) (Fᴴ * B)).re = (moment (pull p ω) (B*F)).re := by
    simpa only [conjTranspose_mul,hb,Complex.conj_re] using
      congrArg Complex.re (hμ.adj (B*F))
  have eq := h.inner B b F
  rw [hb] at eq
  dsimp only at hl
  rw [moment_add,Complex.add_re,heq,eq,Complex.re_sum,h.energy (steady hm ht hu he) hF,one_mul] at hl
  rwa [two_mul,show source G A v = B from rfl]

end Nematic.Response
