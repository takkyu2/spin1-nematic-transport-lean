# Ballistic Spin Transport Without Dipolar Order in the Square-Lattice Spin-1 Quantum Nematic

Consider a single layer of the two-dimensional square lattice $\mathbb{Z}^2$,
where each site carries a spin-one local Hilbert space $\mathbb{C}^3$ and every
undirected nearest-neighbor bond is counted once. With isotropic couplings
$J, K \in \mathbb{R}$ ($K > 0$), no spin anisotropy, and no external field, the
microscopic Hamiltonian is

$$
H = \sum_{\langle x, y \rangle}
  \bigl[J\,\mathbf{S}_x \cdot \mathbf{S}_y - K\,(\mathbf{S}_x \cdot \mathbf{S}_y)^2\bigr],
\qquad K > 0, \qquad -\frac{1}{2} \le j = \frac{J}{K} < 0.
$$

Write $\eta = 1 + 2j$ and $s = 1 - 4\eta$. Every infinite-volume theorem applies
simultaneously to every local limit of exact ground states on even periodic
square tori (`Bulk`) and every translation-invariant energy-density minimizer on
$\mathbb{Z}^2$ (`Minimizes`), without assuming ground-state uniqueness, a
spectral gap, or spin-rotation invariance.

From this single microscopic Hamiltonian we prove four unified results across
eighteen comparison targets in Lean 4.36.0:

**1. Coupling-dependent quadrupolar long-range order across $-1/2 \le j \le -3/8$.**
With $Q^{ab} = S^a S^b + S^b S^a - \frac{4}{3}\delta_{ab} I$, the tensor
Bragg weight

$$
b_{\mathrm{tensor}}
  = \lim_{L \to \infty} \frac{1}{\lvert W_L \rvert^2}
    \sum_{x, y \in W_L} \sum_{a, b = 1}^{3}
      \mathrm{Re}\,\omega(Q_x^{ab} Q_y^{ab}),
\qquad
b_A = \frac{b_{\mathrm{tensor}}}{20},
$$

satisfies the uniform coupling-dependent lower bound

$$
b_{\mathrm{tensor}}
  \ge W(s) = \frac{1}{80} + \frac{1}{4}s + \frac{7}{36}s^2
  \ge \frac{1}{250} + \frac{4}{25}(s + s^2)
$$

throughout $-1/2 \le j \le -3/8$ (`refined_order`, `broad_order`), together
with sharpened endpoint bounds $b_{\mathrm{tensor}} \ge 457/1000$ at
$j = -1/2$ (`order_half`) and $b_{\mathrm{tensor}} \ge 631/50000$ at
$j = -3/8$ (`order_terminal`). In spin-rotation-invariant states, $b_A$ is
exact for every real symmetric traceless matrix $A$ with $\mathrm{tr}(A^2) = 1$
(`component_intensity`). The interval proof uses the same 2,914 stationary
local commutators at both endpoints so that their coupling-dependent residual
cancels identically in the convex combination at each fixed $j$, without
assuming monotonicity in $j$.

**2. Ballistic optical spin transport and a rotation-free pair quota.**
In units of $K$, at each positive imaginary frequency $\nu > 0$ we exhaust the
finite excitation domain $D \uparrow \mathbb{Z}^2$, send the square window
$L \to \infty$, take wave number $q \downarrow 0$, and finally send
$\nu \downarrow 0$. The resulting optical response agrees with the
uniform-current Kubo formula, is independent of finite spectral resolutions,
and admits a Herglotz decomposition
$D_e(a)/K + \int_{E > 0} \nu^2/(\nu^2 + E^2)\,d\mu_{\mathrm{opt}}(E)$
(`optical_formula`), without invoking equivalence with a static boundary
twist. For every representing probability law $\mu$ of the spatially averaged
one-site matrix $R = (1 - p)I/3 + p\,n n^{\mathsf{T}}$
($0 \le p \le 1$, $\lVert n \rVert = 1$), every unit spatial direction $e$,
and every real spin direction $a \in \mathbb{R}^3$,

$$
b_{\mathrm{tensor}} = \frac{8}{3} \int p^2\,d\mu,
\qquad
\frac{D_e(a)}{K} \ge 2 \int p^2 \lvert a \times n \rvert^2\,d\mu,
\qquad
\sum_{i = 1}^{3} \frac{D_e(e_i)}{K} \ge 30\,b_A.
$$

For spin-rotation-invariant states and unit $a$, $D_e(a)/K \ge 10\,b_A$
(`transport`), giving $D_e(a)/K \ge W(s)/2 \ge 1/160$ across
$-1/2 \le j \le -3/8$ (`observable_bounds`). Without assuming spin-rotation
invariance, any two unit spin directions $a, b$ and independent unit spatial
directions $e, f$ obey

$$
\frac{D_e(a) + D_f(b)}{K} \ge 15\,b_A\,(1 - \lvert a \cdot b \rvert)
$$

(`pair_transport`), so two orthogonal spin axes cannot both have zero Drude
weight.

**3. Quantitative $1/r$ real-space decay of spin-dipole correlations.**
Without assuming spin-rotation invariance, for every $r = \lVert x \rVert_\infty \ge 2$
and all unit $a, b \in \mathbb{R}^3$,

$$
\lvert \omega(\mathbf{S}_0 \cdot \mathbf{S}_x) \rvert \le \frac{5500}{r},
\qquad
\bigl\lvert \omega\bigl((a \cdot \mathbf{S}_0)(b \cdot \mathbf{S}_x)\bigr) \bigr\rvert
  \le \frac{5500}{r}
$$

(`spin_decay`, `directional_decay`; the internal scalar proof yields
$\min(2, 5340/r)$ for all $r \ge 1$).

**4. Time-zero random-loop moments and macroscopic-loop probabilities.**
In the random-loop representation on even periodic tori, taking
$\beta \to \infty$ at each fixed torus size first and then passing to any
locally converging subsequence yields a spin-rotation-invariant
energy-density minimizer $\omega$ whose time-zero loop site fractions
$z_\gamma$ obey

$$
\lim \mathbb{E} \sum_{\gamma} z_\gamma^2
  = 3\,b_A = \frac{2}{5} \int p^2\,d\mu,
\qquad
\lim \mathbb{E} \sum_{\gamma} z_\gamma^3
  = \frac{8}{35} \int p^3\,d\mu
  \ge \frac{8}{35} \left(\frac{15}{2}\,b_A\right)^{3/2}
$$

(`loop_identities`), linking the same state directly to optical spin
transport via $10\,x \le 3\,D_e(a)/K$ where $x = \lim \mathbb{E}\sum_\gamma z_\gamma^2$
(`observable_bounds`). Combining both moments in the same finite system gives
an explicit joint tail criterion (`slice_tail`) proving that throughout
$-1/2 \le j \le -3/8$, on all sufficiently large even tori at sufficiently
low temperature (with the cooling threshold allowed to depend on the torus
size), a single loop covers at least $3\%$ of all time-zero sites with
probability exceeding $1/60000$, and at least $1/64$ of all sites with
probability exceeding $1/25000$ (`large_slice`).

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Finite certificates](docs/Certificates.md) ·
[Module index](docs/Modules.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

All eighteen comparison targets listed in [comparator.json](comparator.json) are
closed propositions in the `Nematic` namespace. The independent specification
[Challenge.lean](Challenge.lean) imports only `Mathlib` (668 lines, 29,787
bytes) and places a single intentional `by sorry` placeholder at each target
theorem slot. [Solution.lean](Solution.lean) assembles all eighteen proofs
from an independent copy of the model in [Nematic/Model.lean](Nematic/Model.lean)
and 1,043 further modules under [`Nematic/`](Nematic/), never imports
`Challenge.lean`, contains zero `sorry` placeholders, and depends solely on
Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`model_faithfulness`](Challenge.lean#L632) | Verifies Hermiticity and Casimir value $2$ of the Cartesian spin generators, matrix-unit identities for $S^a S^b$ and $Q^{ab}$, simple torus geometry ($2(L+3)^2$ bonds, degree $\le 4$), Hermiticity of the finite-volume Hamiltonian, and equality of `score` with $-\mathrm{Re}\,\langle \psi, H \psi \rangle$. | [Solution](Solution.lean#L30) |
| [`nonvacuity`](Challenge.lean#L634) | For all real couplings $J, K$, constructs normalized finite-volume ground states, locally convergent subsequences on countable vertex sets, even periodic bulk limits on $\mathbb{Z}^2$, and translation-invariant energy-density minimizers. | [Solution](Solution.lean#L37) |
| [`periodic`](Challenge.lean#L636) | For $K > 0$ and $-1 < J/K < 0$, proves that every local limit of finite even-torus ground states (`Bulk`) is a translation-invariant energy-density minimizer (`Minimizes`). | [Solution](Solution.lean#L40) |
| [`bragg_intensity`](Challenge.lean#L638) | For every translation-invariant state on $\mathbb{Z}^2$, proves `0 ≤ bragg ω`, `bragg ω ≤ window ω F` for every nonempty finite window $F$, and square-window convergence `window ω (square L) → bragg ω`. | [Solution](Solution.lean#L43) |
| [`optical_formula`](Challenge.lean#L640) | For $K > 0$, $-1/2 \le J/K < 0$, and every `Bulk` or `Minimizes` state, proves existence of finite excitation compressions, existence and basis-independence of the ordered optical limits ($D \uparrow \mathbb{Z}^2$, $L \to \infty$, $q \downarrow 0$, $\nu \downarrow 0$), equality with the uniform-current Kubo formula at each $\nu > 0$, nonnegativity of the Drude weight, and the Herglotz representation. | [Solution](Solution.lean#L46) |
| [`transport`](Challenge.lean#L642) | For $K > 0$, $-1/2 \le J/K < 0$, every `Bulk` or `Minimizes` state, and every expanding ultrafilter $U$, proves existence of a uniaxial order law $\mu$ and shows for every representing law $\mu$ that $b_{\mathrm{tensor}} = \frac{8}{3}\int p^2\,d\mu$, $\sum_i D_e(e_i)/K \ge 30\,b_A$, $D_e(a)/K \ge 2\int p^2 \lvert a \times n \rvert^2\,d\mu$, and $D_e(a)/K \ge 10\,b_A$ for isotropic states and unit $a$. | [Solution](Solution.lean#L48) |
| [`pair_transport`](Challenge.lean#L644) | Without assuming spin-rotation invariance, proves $(D_e(a) + D_f(b))/K \ge 15\,b_A\,(1 - \lvert a \cdot b \rvert)$ for arbitrary unit spin axes $a, b$ and independent unit spatial directions $e, f$, over $-1/2 \le J/K < 0$. | [Solution](Solution.lean#L50) |
| [`spin_decay`](Challenge.lean#L646) | For $K > 0$, $-1/2 \le J/K < 0$, every `Bulk` or `Minimizes` state, and every $x \in \mathbb{Z}^2$ with $r = \lVert x \rVert_\infty \ge 2$, proves $\lvert \omega(\mathbf{S}_0 \cdot \mathbf{S}_x) \rvert \le 5500/r$. | [Solution](Solution.lean#L52) |
| [`directional_decay`](Challenge.lean#L648) | Under the same hypotheses without assuming spin-rotation invariance, proves $`\lvert \omega((a \cdot \mathbf{S}_0)(b \cdot \mathbf{S}_x)) \rvert \le 5500/r`$ for all real unit vectors $a, b$ and all $r = \lVert x \rVert_\infty \ge 2$. | [Solution](Solution.lean#L54) |
| [`loop_identities`](Challenge.lean#L650) | For $K > 0$ and $-1/2 \le J/K < 0$, proves convergence and positivity of the finite-torus loop series, existence of zero-temperature ground-space limits and locally converging even-torus subsequences, energy-density minimality and isotropy of every limit $\omega$, and the second- and third-moment identities $\lim \mathbb{E}\sum_\gamma z_\gamma^2 = 3\,b_A = \frac{2}{5}\int p^2\,d\mu$ and $\lim \mathbb{E}\sum_\gamma z_\gamma^3 = \frac{8}{35}\int p^3\,d\mu \ge \frac{8}{35}(15\,b_A/2)^{3/2}$. | [Solution](Solution.lean#L56) |
| [`order_half`](Challenge.lean#L652) | At the equal-weight reflection endpoint $J/K = -1/2$, proves $b_{\mathrm{tensor}} \ge 457/1000$ for every `Bulk` or `Minimizes` state. | [Solution](Solution.lean#L58) |
| [`order_terminal`](Challenge.lean#L654) | At the right endpoint $J/K = -3/8$ ($\eta = 1/4$), proves $b_{\mathrm{tensor}} \ge 631/50000$ independently from the right-hand certificate and strip bound. | [Solution](Solution.lean#L60) |
| [`component_intensity`](Challenge.lean#L656) | For every translation-invariant isotropic state and real symmetric traceless $3 \times 3$ matrices $A, B$, proves $\mathrm{Re}\,\omega(A_x B_y) = \frac{1}{20}\,\mathrm{tr}(AB)\,\mathrm{tensor}(\omega, x, y)$ at every pair $(x, y)$ (including $x = y$) and convergence of the square-window average to $b_A\,\mathrm{tr}(AB)$. | [Solution](Solution.lean#L62) |
| [`broad_order`](Challenge.lean#L658) | Throughout $-1/2 \le J/K \le -3/8$, proves $b_{\mathrm{tensor}} \ge 1/250 + \frac{4}{25}(s + s^2)$ with $s = 1 - 4(1 + 2J/K)$. | [Solution](Solution.lean#L64) |
| [`refined_order`](Challenge.lean#L660) | Throughout $-1/2 \le J/K \le -3/8$, proves the sharper coupling-dependent bound $b_{\mathrm{tensor}} \ge W(s) = \frac{1}{80} + \frac{1}{4}s + \frac{7}{36}s^2$. | [Solution](Solution.lean#L66) |
| [`observable_bounds`](Challenge.lean#L662) | Collects the uniform consequences of $b_{\mathrm{tensor}} \ge W(s) \ge 1/80$ across $-1/2 \le J/K \le -3/8$: spin-trace Drude bound $\ge 3W/2$, isotropic Drude bound $\ge W/2 \ge 1/160$, loop moments $\ge A = 3W/20$ and $\ge B = \frac{8}{35}(3W/8)^{3/2}$, cross-link $10x \le 3 D_e(a)/K$, and single-moment loop-size probability tails on all sufficiently large even tori at sufficiently low temperature. | [Solution](Solution.lean#L68) |
| [`slice_tail`](Challenge.lean#L664) | Combines the second and third time-zero loop moments in the same finite torus: whenever $(1 - \delta)\rho < \frac{3W}{20}(\frac{4}{7}\sqrt{3W/8} - \delta)$ ($0 < \delta < 1$, $\rho \ge 0$), the probability of a loop covering fraction $\ge \delta$ exceeds $\rho$ for all sufficiently large even tori and sufficiently large $\beta$. | [Solution](Solution.lean#L70) |
| [`large_slice`](Challenge.lean#L666) | Instantiates `slice_tail` across $-1/2 \le J/K \le -3/8$: on all sufficiently large even tori at sufficiently large $\beta$, a single time-zero loop covers at least $3/100$ ($3\%$) of all sites with probability $> 1/60000$ and at least $1/64$ with probability $> 1/25000$. | [Solution](Solution.lean#L72) |

## Reading the specification

The spin-one generators are implemented in the Cartesian basis
$`(S^a)_{bc} = -i \varepsilon_{abc}`$ with cyclic indices
$a, b, c \in \mathrm{Fin}\,3 = \{0, 1, 2\}$. In terms of the two-site swap
operator $T$ and unnormalized singlet $P = \lvert \Omega \rangle\langle \Omega \rvert$
($\Omega = \sum_a \lvert a a \rangle$, $P^2 = 3P$), we have
$\mathbf{S}_x \cdot \mathbf{S}_y = T - P$ and
$(\mathbf{S}_x \cdot \mathbf{S}_y)^2 = I + P$, so the negative bond energy is
$K I - J T + (K + J) P$.

| Component | Meaning |
| --- | --- |
| [Words, matrix units, and states](Challenge.lean#L28) | A `Word` is an ordered list of site-indexed matrix units $E_{ab}(x) = \lvert a \rangle\langle b \rvert_x$. `ensembles X` is the closed convex hull of pure-state moment tables on $(\mathbb{C}^3)^{\otimes \lvert X \rvert}$, and `Local` requires every finite restriction to lie in `ensembles X` with consistent moments on overlaps. |
| [Hamiltonian, `score`, and `Ground`](Challenge.lean#L75) | `hamiltonian J K E` sums $J\,\mathbf{S}_x \cdot \mathbf{S}_y - K(\mathbf{S}_x \cdot \mathbf{S}_y)^2$ once per edge in a simple bond set `E` with no additive shift. `score` sums the negative bond energy `gain`, and `Ground` maximizes `score` over `ensembles X`. |
| [Periodic tori, `Bulk`, and `Minimizes`](Challenge.lean#L117) | `torus L` is the periodic square torus of side $L + 3$ ($2(L + 3)^2$ bonds). `Bulk` takes local limits along diverging even side lengths $L_n + 3$; `Minimizes` minimizes the two-bond per-site energy density among all translation-invariant local states (`TI`). |
| [Quadrupole tensor, `bragg`, and `Quadrupolar`](Challenge.lean#L134) | `tensor ω x y` sums $\mathrm{Re}\,\omega(Q_x^{ab} Q_y^{ab})$ over all nine ordered pairs $(a, b)$ without one-point subtraction; `bragg ω` is the infimum of `window ω F` over nonempty finite $F \subset \mathbb{Z}^2$, proved equal to the square-window limit in `bragg_intensity`. `Quadrupolar A` designates real symmetric traceless $3 \times 3$ matrices. |
| [Order-mean laws and `Isotropic`](Challenge.lean#L220) | Along any expanding ultrafilter `U ≤ atTop`, `OrderMean.joint U ω w l` averages each matrix unit in `l` sequentially using difference sampling on squares of side $L + 3$, and `OrderMean.Law` represents the resulting moments by a probability measure $\mu$ on $(p, n) \in [0, 1] \times S^2$ via $R = (1 - p)I/3 + p\,n n^{\mathsf{T}}$. `Isotropic ω` requires invariance under all orthogonal frames $R^{\mathsf{T}} R = I$, which coincides with $SO(3)$ invariance because $R$ and $-R$ induce the same quadratic matrix-unit action. |
| [Local excitation modes and optical response](Challenge.lean#L266) | `Response.Modes` compresses the commutator $\delta_D F = [H_D, F]$ onto operators supported inside $D$ (commuting with all matrix units outside $D$), with nonnegative eigenvalues $E_i \ge 0$ and amplitudes $a_i(F)$ reproducing $\omega(F^\dagger G)$. `optical` and `drude` take $D \uparrow \mathbb{Z}^2$, $L \to \infty$, $q \downarrow 0$, and $\nu \downarrow 0$ in order, in units of $K$; `kubo` forms the uniform-current response $\kappa_e - \lvert W_L \rvert^{-1} \sum_i 2 E_i \lvert a_i(I_L) \rvert^2 / (\nu^2 + E_i^2)$. |
| [Real-space spin correlations](Challenge.lean#L418) | `Velocity.spinCorr ω z` is $\omega(\mathbf{S}_0 \cdot \mathbf{S}_z)$, `Velocity.dir ω a b z` is $\omega((a \cdot \mathbf{S}_0)(b \cdot \mathbf{S}_z))$, and `separation x` is the $\ell^\infty$ norm $\max(\lvert x_1 \rvert, \lvert x_2 \rvert)$. |
| [Time-zero random loops and tail events](Challenge.lean#L438) | `Loops.History E n` lists $n$ bond events (swap at rate $-J$ or bar at rate $K + J$); `Loop w` is the quotient by the wiring equivalence relation `Arc w` connecting layers $0, \ldots, n$ periodically; `fraction w γ` is the fraction $z_\gamma$ of time-zero sites in loop $\gamma$; `occupation` and `chance` give $`\mathbb{E}_\beta[\sum_\gamma z_\gamma^q]`$ ($q = 2, 3$) and $`\mathbb{P}_\beta(\exists \gamma,\, z_\gamma \ge \delta)`$ on `torus M`. |

### Order of limits and explicit non-claims

* **Ground-state correlations:** fix a finite even torus and take a zero-temperature ground state (allowing mixtures), pass to a locally converging subsequence on all local words, and then expand the square window. Starting from `Minimizes` requires only the window limit.
* **Optical response:** fix $\nu > 0$, wave number $q > 0$, and window $L$; let $D \uparrow \mathbb{Z}^2$, then $L \to \infty$, then $q \downarrow 0$, and finally $\nu \downarrow 0$. For the uniform-current Kubo formula at each fixed $\nu > 0$, convergence holds for all sufficiently large $L$ and (given $L$) all sufficiently large $D$. No equality with a static boundary-twist helicity modulus is claimed.
* **Random loops:** at each fixed even torus side length $M + 3$, take $\beta \to \infty$ first; then pass to a locally converging subsequence as $M \to \infty$. In `observable_bounds`, `slice_tail`, and `large_slice`, the macroscopic-loop probability bounds hold for all sufficiently large even side lengths $M + 3$ and sufficiently large $\beta$, where the cooling threshold $\beta_0$ may depend on $M$.
* **Outside scope:** positive-temperature quadrupolar order or macroscopic loops, quadrupolar order bounds above $J/K = -3/8$, ground-state or order-law uniqueness, and a full limiting distribution of ranked time-zero loop fractions are not claimed here.

## How the proof works

The 1,044 modules under [`Nematic/`](Nematic/) organize the proof into five
interlocking components (detailed in [docs/Proof.md](docs/Proof.md) and
[docs/Certificates.md](docs/Certificates.md)):

1. **Uniaxial spatial-average decomposition (`OrderMean`, `OrderLaw`).**
   Conditioning on distant Hermitian involutions $(I \pm A)/2$ splits any
   translation-invariant energy-density minimizer inside the minimizing face.
   Extreme points factorize across sequentially averaged single-site matrix
   units, and the two- and three-site sign inequalities over $-1 < J/K < 0$
   force every extreme one-site matrix into the uniaxial family
   $R = (1 - p)I/3 + p\,n n^{\mathsf{T}}$, yielding a representing probability
   law $\mu$ with $b_{\mathrm{tensor}} = \frac{8}{3}\int p^2\,d\mu$.
2. **Local excitation compression, Kubo equivalence, and Ward transport bounds (`Moments`, `OpticalFormula`, `Transport`, `AxisPair`).**
   First and second variations of local perturbations in any density minimizer
   show $\omega(F^\dagger \delta_D G) = \omega((\delta_D F)^\dagger G)$ and
   $\omega(F^\dagger \delta_D F) \ge 0$, producing finite nonnegative spectral
   resolutions without assuming a finite-volume eigenvector or spectral gap.
   Explicit factorial moment bounds $\lvert c_k \rvert \le C (144)^k k!$ and
   Stieltjes-kernel polynomial approximations establish existence and
   basis-independence of all ordered limits and match the uniform-current Kubo
   formula via discrete summation by parts. Testing the Gaussian susceptibility
   bound with $A = p(m n^{\mathsf{T}} + n m^{\mathsf{T}})$ ($m = a \times n$)
   at fixed $\nu > 0$ before passing to the closed convex hull and $\nu \downarrow 0$
   proves $D_e(a)/K \ge 2\int p^2 \lvert a \times n \rvert^2\,d\mu$ and the
   rotation-free pair quota $(D_e(a) + D_f(b))/K \ge 15\,b_A(1 - \lvert a \cdot b \rvert)$.
3. **Infinite-volume reflection positivity and $1/r$ dipole decay (`ReflectionLaw`, `LowPass`, `Rectangles`, `SpinDecay`, `DirectionalDecay`).**
   Weighted bond-reflection comparisons on finite tori combined with dyadic
   square-shell cutoffs ($O(1/n)$ Dirichlet energy) transfer reflection
   positivity directly to any translation-invariant minimizer without assuming
   reflection symmetry, yielding $\lvert D(r, z) \rvert \le D(d, 0)$ for odd
   $d \le r$. On an extreme minimizer in a principal frame where off-diagonal
   $X_{ij} = E_{ij} + E_{ji}$ have vanishing square-average variance, a
   Grönwall finite-propagation bound, finite-cutoff sine low-pass filter, and
   dyadic rectangle-doubling variance bound control the sum of correlations
   between two separated segments of length $L$ by $534 L$. Pairing adjacent sites
   on the far segment enforces $L^2 \lvert D(r, z) \rvert \le 1068 L$, giving
   $5340/r$ by Krein–Milman and $5500/r$ for arbitrary spin axes via bond
   reflection.
4. **Time-zero random-loop moments and joint size-bias tail (`LoopTheorem`, `Angular`, `Observable`, `SizeBias`).**
   Expanding $e^{\beta G}$ ($G = -H - K\lvert E \rvert I$) expresses
   $\langle Z^2 \rangle_\beta$ and $\langle Z^3 \rangle_\beta$ (for
   $`Z = N^{-1} \sum_x (E_{00}(x) - I/3)`$) as $`\frac{2}{9}\mathbb{E}_\beta\sum_\gamma z_\gamma^2`$
   and $`\frac{2}{27}\mathbb{E}_\beta\sum_\gamma z_\gamma^3`$. A uniform
   finite-volume gradient bound compares full-torus averages to fixed-size
   windows without divisibility assumptions; an exact 13-ray rational spherical
   design (axes, face diagonals, and body diagonals with weights
   $2/21, 8/105, 9/140$) evaluates the isotropic averages directly by polynomial
   identities, yielding $3\,b_A$ and $\frac{8}{35}\int p^3\,d\mu$. On every
   configuration, $`\sum_\gamma z_\gamma^3 - \delta \sum_\gamma z_\gamma^2 \le (1 - \delta)\mathbf{1}_{\{\max_\gamma z_\gamma \ge \delta\}}`$,
   giving the $> 1/60000$ ($3\%$) and $> 1/25000$ ($1/64$) probabilities across
   $-1/2 \le j \le -3/8$.
5. **Coupling-dependent quadrupolar order through $j = -3/8$ (`Quilt*`, `EndpointB*`, `EndpointC*`, `Span`, `MainWindow`).**
   Three width-4 strip variational states (`Weave`, `Crossing`, `RightBand`,
   with auxiliary dimensions 33, 33, and 45 and exact positive reset and
   four-spin seam couplers) provide certified affine lower bounds on the reduced
   bond gain $G(\eta) = 5c + 3\eta d$. At $\eta = 0$ and $\eta = 1/4$, exact
   integer Gram matrices (532 and 797 point-group orbits), reflection squares,
   certified $\ell^\infty < 15$ lattice Green enclosures (`GreenNumbers`,
   precision $10^{-12}$), and signed Fourier filters yield upper bounds on
   $5c$ and $5c + \frac{3}{4}d$ that share the exact same 2,914 stationary local
   commutators. Taking the convex combination $(1 - 4\eta)\cdot\text{left} + 4\eta\cdot\text{right}$
   cancels the unknown commutator expectation identically in the same state,
   and nonnegative Bernstein decompositions over three subintervals of
   $[0, 1/4]$ establish $b_{\mathrm{tensor}} \ge \frac{1}{80} + \frac{1}{4}s + \frac{7}{36}s^2$.

Numerical optimization was used offline only to search for candidate strip
tensors, Gram factors, and filter coefficients. Every integer entering the proof
is stored directly in Lean source and verified inside the Lean kernel; no
floating-point solver output or external binary data file is trusted.

## Verification and reproduction

This repository pins Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)
and Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) via
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and
[lake-manifest.json](lake-manifest.json). All auxiliary Python scripts use only
the standard library. To verify the recorded input manifest offline without
installing Lean:

```sh
python3 -B scripts/check.py --manifest
```

On a fresh Linux checkout with Lean 4.36.0, `leanexport`, `lake comparator`,
`bwrap`, and `con-ron` installed, fetch the pinned Mathlib cache once and run
the single-pass verification and dual-kernel comparison scripts:

```sh
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
./scripts/compare.sh
```

[`scripts/verify.sh`](scripts/verify.sh) audits toolchain and dependency pins,
canonical Apache-2.0 licensing, metadata consistency, repository size and line
limits, `module` headers, prohibited tokens, import reachability, byte-exact
reproducibility of [`docs/Modules.md`](docs/Modules.md) and
[`Nematic/GreenNumbers.lean`](Nematic/GreenNumbers.lean), and the independent
exact-rational interpolation check ([`scripts/margins.py`](scripts/margins.py));
performs a single clean build of all 1,046 project modules (`Challenge`,
`Solution`, and 1,044 `Nematic/` modules) into an isolated temporary directory;
checks [`Axioms.lean`](Axioms.lean); and runs
[`scripts/Interface.lean`](scripts/Interface.lean) across all 22,709 local
kernel declarations in `Solution` and 283 non-placeholder declarations in
`Challenge`. [`scripts/compare.sh`](scripts/compare.sh) re-checks the verified
build's input and artifact digests, exports fresh `Challenge` and `Solution`
environments via `leanexport`, writes a temporary configuration enabling
`con-ron --jobs=2 --verified` (keeping the committed
[`comparator.json`](comparator.json) free of `external_kernels`), and verifies
all eighteen targets with both `con-ron` and Lean's default kernel. Full
measured timings, memory footprints, logs, and fingerprints are documented in
[docs/Verification.md](docs/Verification.md).

## Provenance and licensing

Authored and maintained by Kou Misaki (Sakana AI,
[ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066)) and
released under the [Apache License 2.0](LICENSE). Under the author's research
direction and specification review, OpenAI Codex designed and implemented the
Lean 4 proofs, certificate checkers, verification scripts, and documentation.
This formalization builds on the author's companion Apache-2.0 repositories
[`spin1-nematic-lean`](https://github.com/takkyu2/spin1-nematic-lean)
(Zenodo: [10.5281/zenodo.25564888](https://doi.org/10.5281/zenodo.25564888)),
[`honeycomb-neel-lean`](https://github.com/takkyu2/honeycomb-neel-lean)
(Zenodo: [10.5281/zenodo.25307449](https://doi.org/10.5281/zenodo.25307449)),
and [`square-xy-bec-lean`](https://github.com/takkyu2/square-xy-bec-lean)
(Palomar Registry: `PALOMAR-2026-12-19-000307`). The verification results
recorded here constitute a local self-assessment and do not constitute
independent peer review or a hosted Palomar runner verdict.
