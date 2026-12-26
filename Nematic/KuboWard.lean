module

public import Nematic.LocalSpectral
public import Nematic.KuboAtom

/-!
# Ward inequality for the exact finite compression, including zero modes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic.Response

open Matrix
open scoped InnerProductSpace

open SpinKubo

def trial (s : ℂ) (ν e : ℝ) := (-Complex.I * (line ν (e^2) : ℂ)) * s

theorem scalar_ward (b s : ℂ) {ν e : ℝ} (hν : 0 < ν) (he : 0 ≤ e) :
    2*(conj b * s).im + e*‖trial s ν e‖^2 ≤ 2*(conj b * trial s ν e).re +
      e*‖s‖^2*line ν (e^2) + e*‖b‖^2/ν^2 := by
  let t := line ν (e^2)
  have ht : ν^2 * (1-t) = e^2*t := by
    unfold t line
    field_simp
    ring
  have hh : 0 ≤ e*((b.re-e*t*s.im)^2 + (b.im+e*t*s.re)^2) := by positivity
  have hb : ‖b‖^2 = b.re^2 + b.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have hs : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have hf : ‖trial s ν e‖^2 = t^2 * ‖s‖^2 := by
    simp [trial,t,Complex.norm_real,mul_pow]
  rw [hf,hb,hs]
  simp only [trial,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  rw [show line ν (e^2) = t from rfl,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < ν^2)]
  linear_combination hh + (2*(b.re*s.im-b.im*s.re)-e*t*(s.re^2+s.im^2)) * ht

theorem weighted_ward {n : ℕ} {E : Fin n → ℝ} (he : ∀ i, 0 ≤ E i)
    (b s : Fin n → ℂ) (d : ℝ) {ν : ℝ} (hν : 0 < ν)
    (hg : ∀ f : Fin n → ℂ, 2 * (∑ i, (conj (b i) * f i).re) - d / 2 ≤
      ∑ i, E i * ‖f i‖^2) :
    4 * (∑ i, (conj (b i) * s i).im) - d - 2 * (∑ i, E i * ‖b i‖^2) / ν^2 ≤
      transform (weight E s) (squares E) ν := by
  have h := hg fun i => trial (s i) ν (E i)
  have hp := Finset.sum_le_sum (s:=Finset.univ) fun i _ => scalar_ward (b i) (s i) hν (he i)
  have hh : transform (weight E s) (squares E) ν =
      2 * ∑ i, E i * ‖s i‖^2 * line ν ((E i)^2) := by
    simp only [transform,weight,squares,Finset.mul_sum,mul_assoc]
  rw [hh,mul_div_assoc]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hp
  linarith only [hp,h]

variable {X : Type} [Fintype X] {J : ℝ} {S : X → Prop} {p : X ↪ Cell} {ω : State}
  {G : Bonds X} {A : Mat} {n : ℕ} {E : Fin n → ℝ} {a : Op X → Fin n → ℂ}

/-- Both the local source and the spin density are inside the finite
test space. The spectral sum is taken before any optical limits. -/
theorem Modes.ward (hm : Minimizes J 1 ω) (ht : 0 ≤ 1+2*J) (hu : 0 ≤ -J)
    (he : Neighborhood p G S)
    (h : Modes (pull p ω) (hamiltonian J 1 G) S n E a)
    (hr : ∀ i j, (A i j).im = 0) (ha : Aᴴ = A)
    (v : X → ℝ) (hv : ∀ x, ¬S x → v x = 0) (b : source G A v ∈ interior S)
    (D : Op X) {ν : ℝ} (hν : 0 < ν) :
    let B := source G A v
    let m := pull p ω
    4 * (moment m (B*D)).im - rSize A * dirichlet G v -
      2*(moment m (excitation B (hamiltonian J 1 G))).re/ν^2 ≤
      transform (weight E (a D)) (squares E) ν := by
  have hb := h.inner _ b D
  rw [source_herm G v ha] at hb
  dsimp only
  rw [hb,Complex.im_sum,h.energy (steady hm ht hu he) b]
  exact weighted_ward h.nonneg _ _ _ hν (h.susceptibility hm ht hu he hr ha v hv b)

end Nematic.Response
