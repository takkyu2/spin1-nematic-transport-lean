# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Finite certificates](Certificates.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

This document summarizes the complete mathematical proof implemented in Lean 4
across the 1,044 modules under [`Nematic/`](../Nematic/). Every identity,
hypothesis, limit order, and numerical constant below matches the Lean source
code directly.

## 1. Microscopic model, thermodynamic limits, and quadrupolar normalization

Each site of a finite simple graph $(X, E)$ carries $\mathbb{C}^3$ with
Cartesian spin-1 generators $`(S^a)_{bc} = -i \varepsilon_{abc}`$
($a, b, c \in \{0, 1, 2\}$). Writing $T$ for the two-site swap operator and
$P = \lvert \Omega \rangle\langle \Omega \rvert$ ($\Omega = \sum_a \lvert aa \rangle$,
$P^2 = 3P$), [`Nematic/Algebra.lean`](../Nematic/Algebra.lean) verifies
$\mathbf{S}_x \cdot \mathbf{S}_y = T - P$ and
$(\mathbf{S}_x \cdot \mathbf{S}_y)^2 = I + P$, so the microscopic Hamiltonian

$$
H = \sum_{\langle x, y \rangle}
  \bigl[J\,\mathbf{S}_x \cdot \mathbf{S}_y - K\,(\mathbf{S}_x \cdot \mathbf{S}_y)^2\bigr]
$$

has negative single-bond energy `gain` equal to $K I - J T + (K + J) P$.
States are represented by moment tables on ordered `Word`s of matrix units
$E_{ab}(x) = \lvert a \rangle\langle b \rvert_x$; finite restrictions must lie
in the closed convex hull of normalized pure-state moment tables on the full
Hilbert space, with consistent moments on overlaps (`Local`).

* [`Nematic/Ground.lean`](../Nematic/Ground.lean) and
  [`Nematic/Density.lean`](../Nematic/Density.lean) establish `nonvacuity`
  (existence of finite-volume ground states, locally convergent subsequences,
  even-torus bulk limits `Bulk`, and translation-invariant energy-density
  minimizers `Minimizes` for all real $J, K$).
* [`Nematic/Perron.lean`](../Nematic/Perron.lean) and
  [`Nematic/Thermodynamics.lean`](../Nematic/Thermodynamics.lean) establish
  `periodic` for $K > 0$ and $-1 < J/K < 0$: any local limit of ground states on
  even periodic tori of side $L_n + 3 \to \infty$ (without assuming uniqueness
  or spectral gap) is translation-invariant and minimizes the two-bond energy
  density.
* [`Nematic/Bragg.lean`](../Nematic/Bragg.lean) proves `bragg_intensity`: for
  every translation-invariant state $\omega$, the infimum `bragg ω` of
  $\lvert F \rvert^{-2} \sum_{x, y \in F} \sum_{a, b} \mathrm{Re}\,\omega(Q_x^{ab} Q_y^{ab})$
  over nonempty finite $F \subset \mathbb{Z}^2$ is nonnegative and equals the
  limit along square windows $W_L = \{0, \ldots, L + 2\}^2$.
* [`Nematic/InvariantPair.lean`](../Nematic/InvariantPair.lean) and
  [`Nematic/Component.lean`](../Nematic/Component.lean) prove
  `component_intensity`. Under `Isotropic ω` (invariance under all orthogonal
  $3 \times 3$ frames $R^{\mathsf{T}} R = I$, equivalent to $SO(3)$ invariance
  since $R$ and $-R$ induce the same quadratic matrix-unit action), applying
  axis sign flips, coordinate permutations, and the rational orthogonal matrix
  with first row $(3/5, 4/5, 0)$ forces the fourth-rank correlation tensor
  $f_{ijkl} = \mathrm{Re}\,\omega(E_{ij}(x) E_{kl}(y))$ into the isotropic form
  $P \delta_{ij}\delta_{kl} + Q \delta_{ik}\delta_{jl} + R' \delta_{il}\delta_{jk}$
  at every $(x, y)$, including $x = y$. Contracting with any real symmetric
  traceless $A, B$ kills the $P$ term and uses
  $\sum_{a, b} \mathrm{tr}[(Q^{ab})^2] = 20$ ([`Nematic/Frame.lean`](../Nematic/Frame.lean))
  to give $\mathrm{Re}\,\omega(A_x B_y) = \frac{1}{20}\mathrm{tr}(AB)\,\mathrm{tensor}(\omega, x, y)$
  and square-window limit $b_A\,\mathrm{tr}(AB)$ with $b_A = b_{\mathrm{tensor}}/20$.

## 2. Uniaxial decomposition and order-mean laws

Working directly on any translation-invariant energy-density minimizer $\omega$
for $K > 0$ and $-1 < J/K < 0$ (without assuming convergence from finite tori):

* [`Nematic/OrderMean.lean`](../Nematic/OrderMean.lean) and
  [`Nematic/OrderLift.lean`](../Nematic/OrderLift.lean) fix an expanding
  ultrafilter $U \le \mathrm{atTop}$ and define sequential difference-sampled
  averages `joint U ω w l`, averaging the factors in `l` one by one from right
  to left while holding earlier coordinates fixed.
* [`Nematic/OrderFace.lean`](../Nematic/OrderFace.lean) conditions at infinity
  using projections $(I \pm A)/2$ for Hermitian involutions $A$. By linearity of
  the energy density, each nonzero conditioned component normalizes back to a
  translation-invariant minimizer.
* [`Nematic/OrderAxis.lean`](../Nematic/OrderAxis.lean),
  [`Nematic/Orientation.lean`](../Nematic/Orientation.lean), and
  [`Nematic/Axis.lean`](../Nematic/Axis.lean) show that extreme points of the
  closed convex hull factorize across all averaged factors into a common
  single-site matrix $R$, which the two- and three-site sign inequalities in
  arbitrary orthogonal frames force to have the uniaxial form
  $R = (1 - p)I/3 + p\,n n^{\mathsf{T}}$ ($p \in [0, 1]$, $n \in S^2$).
* [`Nematic/OrderLaw.lean`](../Nematic/OrderLaw.lean) and
  [`Nematic/OrderTensor.lean`](../Nematic/OrderTensor.lean) use compactness of
  probability measures on $[0, 1] \times S^2$ to produce a representing law
  $\mu$ for all real moments of `joint U ω []`, proving
  $b_{\mathrm{tensor}} = \frac{8}{3} \int p^2\,d\mu$ (independent of the choice
  of $U$ or $\mu$).

## 3. Local excitation compression, optical Kubo formula, and ballistic spin transport

Rescaling energies to units of $K = 1$ with $j = J/K \in [-1/2, 0)$:

* **Finite-domain spectral compression.** For each finite domain $D \subset \mathbb{Z}^2$,
  let $H_D$ sum all bonds incident to $D$, and restrict test operators $F$ to
  the interior algebra commuting with all matrix units outside $D$. First and
  second variations of local unitary perturbations in a minimizer yield
  $\omega(F^\dagger \delta_D G) = \omega((\delta_D F)^\dagger G)$ and
  $\omega(F^\dagger \delta_D F) \ge 0$ where $\delta_D F = [H_D, F]$
  ([`Nematic/LocalSpectral.lean`](../Nematic/LocalSpectral.lean)).
  Compressing $\delta_D$ onto the finite-dimensional GNS image of interior
  operators ([`Nematic/Compression.lean`](../Nematic/Compression.lean)) yields
  nonnegative eigenvalues $E_t \ge 0$ and amplitudes $a_t(F)$ reproducing
  $\omega(F^\dagger G)$ and $a_t(\delta_D F) = E_t a_t(F)$, without assuming
  finite-volume eigenvectors or spectral gaps.
* **Factorial moment bounds and ordered optical limits.** Writing
  $c_k(B, A; x - y) = \lim_{D \uparrow \mathbb{Z}^2} \mathrm{Re}\,\omega([B_x, \delta_D^k A_y])$,
  [`Nematic/Iterates.lean`](../Nematic/Iterates.lean) and
  [`Nematic/CommKernel.lean`](../Nematic/CommKernel.lean) prove that $c_k$
  stabilizes on all sufficiently large $D$, vanishes for
  $\lVert x - y \rVert_\infty > k$, and satisfies
  $\lvert c_k \rvert \le 2 \lVert B \rVert_{\mathrm{ent}} \lVert A \rVert_{\mathrm{ent}} 144^k k!$.
  For $A = a \cdot \mathbf{S}$, global spin conservation forces
  $\sum_z c_k(A, A; z) = 0$ ([`Nematic/Conservation.lean`](../Nematic/Conservation.lean)),
  and for cosine/sine probes on squares $W_L$ the $q \downarrow 0$ limit of the
  $n$-th spectral moment equals
  $m_n = -\frac{1}{2} \sum_{\lVert z \rVert_\infty \le 2n + 1} (e \cdot z)^2 c_{2n+1}(z)$
  ([`Nematic/OpticalMoments.lean`](../Nematic/OpticalMoments.lean)), bounded by
  $C (2304 (n + 1))^{2n}$ ([`Nematic/Growth.lean`](../Nematic/Growth.lean)).
  Polynomial approximations of the Stieltjes kernel $\nu^2/(\nu^2 + t)$
  (adapted from `HoneycombLean.Ward` in
  [`Nematic/KuboApproximation.lean`](../Nematic/KuboApproximation.lean)–[`Nematic/KuboProducts.lean`](../Nematic/KuboProducts.lean))
  establish existence, resolution independence, and the Herglotz representation
  $F_e(a, \nu) = D_e(a)/K + \int_{E > 0} \nu^2/(\nu^2 + E^2)\,d\mu_{\mathrm{opt}}(E)$
  ([`Nematic/Optical.lean`](../Nematic/Optical.lean)).
* **Uniform-current Kubo equivalence.** Defining bond currents
  $j_{x, b} = i [h_{x, b}, S_x]$ and $I_L = \sum_{x \in W_L, b} e_b j_{x, b}$,
  [`Nematic/Continuity.lean`](../Nematic/Continuity.lean),
  [`Nematic/Diamagnetic.lean`](../Nematic/Diamagnetic.lean),
  [`Nematic/CurrentMoment.lean`](../Nematic/CurrentMoment.lean), and
  [`Nematic/UniformCurrent.lean`](../Nematic/UniformCurrent.lean) prove
  $m_0 = \kappa_e = \sum_b e_b^2 \omega([S_0, [h_{0, b}, S_0]])$ and match the
  shifted oscillator-strength moments of $I_L$ to $m_{n+1}$ via discrete
  summation by parts, yielding `optical_formula` at every $\nu > 0$ along the
  iterated filter $L \to \infty$ then $D \uparrow \mathbb{Z}^2$.
* **Ward inequality, directional Drude weight, and rotation-free pair quota.**
  For any real symmetric $3 \times 3$ matrix $A$, testing the Gaussian
  susceptibility bound with $X_f = \sum_x (\Delta f)(x) A_x$
  ([`Nematic/KuboWard.lean`](../Nematic/KuboWard.lean),
  [`Nematic/WindowWard.lean`](../Nematic/WindowWard.lean),
  [`Nematic/WardBound.lean`](../Nematic/WardBound.lean)) gives
  $F_e(a, \nu) \ge 2 \omega(i [S, A]) - \lVert A \rVert_F^2$ at every fixed
  $\nu > 0$ (the $\Delta^2 / \nu^2$ remainder vanishes as $q \downarrow 0$).
  On each uniaxial component $(p, n)$, choosing
  $A = p(m n^{\mathsf{T}} + n m^{\mathsf{T}})$ with $m = a \times n$ gives
  $2 \omega(i[S, A]) - \lVert A \rVert_F^2 = 2 p^2 \lvert a \times n \rvert^2$.
  Passing to the closed convex hull at fixed $\nu > 0$ via polynomial upper
  bounds on $F_e(a, \nu)$ ([`Nematic/MixWard.lean`](../Nematic/MixWard.lean),
  [`Nematic/Drude.lean`](../Nematic/Drude.lean)) and then sending
  $\nu \downarrow 0$ proves $D_e(a)/K \ge 2 \int p^2 \lvert a \times n \rvert^2\,d\mu$.
  Summing over the three coordinate axes gives $\sum_i D_e(e_i)/K \ge 30\,b_A$;
  a Householder rotation ([`Nematic/IsotropicDrude.lean`](../Nematic/IsotropicDrude.lean))
  gives $D_e(a)/K \ge 10\,b_A$ for isotropic states (`transport`). Without
  isotropy, for any unit $a, b, n \in S^2$ with $x = a \cdot n$, $y = b \cdot n$,
  and $t = 1 + \lvert a \cdot b \rvert$, expanding
  $0 \le \lVert x a + y b - t n \rVert^2 \le t(t - x^2 - y^2)$ proves
  $\lvert a \times n \rvert^2 + \lvert b \times n \rvert^2 \ge 1 - \lvert a \cdot b \rvert$,
  yielding $(D_e(a) + D_f(b))/K \ge 15\,b_A (1 - \lvert a \cdot b \rvert)$
  ([`Nematic/AxisPair.lean`](../Nematic/AxisPair.lean), `pair_transport`).

## 4. Infinite-volume reflection positivity and $1/r$ dipole decay

Fix $K = 1$, $u = -J \in (0, 1/2]$, and a translation-invariant minimizer $\omega$:

* **Weighted energy capacity and infinite-volume bond reflection.**
  Finite-torus reflection comparison proves the site-weighted gain bound
  $\sum_{\langle xy \rangle} f_x f_y \langle g_{xy} \rangle_\psi \le e \sum_x f_x^2$
  for arbitrary real weights $f$ ([`Nematic/WeightedBond.lean`](../Nematic/WeightedBond.lean)–[`Nematic/WeightedEmbedding.lean`](../Nematic/WeightedEmbedding.lean)).
  Using a dyadic average of $n + 1$ mirror-symmetric square-shell cutoffs with
  Dirichlet energy $\le 49/(n + 1)$ ([`Nematic/MirrorCapacity.lean`](../Nematic/MirrorCapacity.lean)),
  the unnormalized gain deficit $D_n(\omega)$ tends to zero, allowing selection
  of pure-state vectors $\psi_n$ with $D_n(\psi_n) \to 0$
  ([`Nematic/RoomSelection.lean`](../Nematic/RoomSelection.lean)). Doubling the
  half-space wave-function matrix $Z$ via positive block completion
  ([`Nematic/CompletionC.lean`](../Nematic/CompletionC.lean),
  [`Nematic/MirrorDouble.lean`](../Nematic/MirrorDouble.lean)) and propagating
  the kernel nullspace from the mirror boundary into the half-plane via positive
  Jordan decompositions and internal commutators
  ([`Nematic/MirrorJordan.lean`](../Nematic/MirrorJordan.lean),
  [`Nematic/MirrorSpin.lean`](../Nematic/MirrorSpin.lean),
  [`Nematic/MirrorTest.lean`](../Nematic/MirrorTest.lean)) establishes the
  infinite-volume reflection inequality
  $2 \mathrm{Re}\,\omega(F \theta G) \le \mathrm{Re}\,\omega(F \theta F) + \mathrm{Re}\,\omega(G \theta G)$
  for all real-linear right-half-plane operators $F, G$ without assuming
  reflection symmetry ([`Nematic/ReflectionLaw.lean`](../Nematic/ReflectionLaw.lean)).
  Setting $D(x) = -\mathrm{Re}\,\omega(\mathbf{S}_0 \cdot \mathbf{S}_x)$ yields
  $2 \lvert D(i + j + 1, z) \rvert \le D(2i + 1, 0) + D(2j + 1, 0)$ and hence
  $\lvert D(r, z) \rvert \le D(d, 0)$ for every odd $1 \le d \le r$
  ([`Nematic/ReflectedSpin.lean`](../Nematic/ReflectedSpin.lean),
  [`Nematic/ReflectedAxis.lean`](../Nematic/ReflectedAxis.lean)).
* **Finite-time propagation, sine low-pass filter, and rectangle doubling.**
  A Grönwall finite-speed bound on a $C^*$-algebra weighted by $2^{d_i}$ yields
  $\lVert [H_D - H_F, B_t] \rVert \le C_r(T) = 48 (2r + 3)^2 e^{96 T} 2^{-r}$
  ([`Nematic/Truncation.lean`](../Nematic/Truncation.lean)). Integrating the
  mode sine oscillation against $I(v) = \int_0^v (\sin u / u)\,du$ normalized at
  the finite cutoff $q = 2 + T \sum_k E_k$ yields a bounded low-pass weight
  $w_k = 1 - I(T E_k)/I(q)$ satisfying $\lvert w_k \rvert \le 3$ and
  $T E_k \lvert w_k \rvert \le 4$ ([`Nematic/LowPass.lean`](../Nematic/LowPass.lean)).
  Combining Gaussian domination with the capacity cutoff gives a dual gradient
  bound ([`Nematic/GradientCap.lean`](../Nematic/GradientCap.lean)), which via
  dyadic window doubling proves $V(w, w) \le 21/(2w)$ and
  $V(32k, k) \le 28/(32k)$ whenever $V(n, n) \to 0$
  ([`Nematic/Rectangles.lean`](../Nematic/Rectangles.lean)). Thickening a
  segment $I$ of length $L$ ($L = 32k$, $k \ge 4$) to a $32k \times k$ rectangle
  and applying the low-pass filter at $T = L/128$ bounds the correlation sum
  between $I$ and $I' = I + (3L, 0)$ by $178 L$ per operator
  ([`Nematic/LineAverage.lean`](../Nematic/LineAverage.lean),
  [`Nematic/Separated.lean`](../Nematic/Separated.lean)).
* **Extreme-point diagonalization, site pairing, and directional extension.**
  For an extreme minimizer $\eta$ ([`Nematic/ExtremeFace.lean`](../Nematic/ExtremeFace.lean)),
  rotating into a frame diagonalizing the one-site density matrix makes the
  square-average variance of each off-diagonal $X_{ij} = E_{ij} + E_{ji}$ vanish
  ([`Nematic/ClearAxis.lean`](../Nematic/ClearAxis.lean)). Two-site swap and
  singlet positivity imply $\lvert D(y - x) \rvert \le \sum_{i < j} \mathrm{Re}\,\eta'(X_{ij, x} X_{ij, y})$
  ([`Nematic/Majorant.lean`](../Nematic/Majorant.lean)). For $r \ge 512$, taking
  $k = \lfloor r/128 \rfloor$ and $L = 32k$ ($4L \le r \le 5L$) and pairing
  adjacent sites on $I'$ forces one of each pair to sit at odd horizontal
  distance $\le r$, yielding $L^2 \lvert D(r, z) \rvert \le 2 \cdot 3 \cdot 178 L = 1068 L$
  and $\lvert D(r, z) \rvert \le 5340/r$ ([`Nematic/Counting.lean`](../Nematic/Counting.lean));
  $r < 512$ is covered by $\lvert D(x) \rvert \le 2$. Krein–Milman extends
  $\min(2, 5340/r)$ to all minimizers (`spin_decay`,
  [`Nematic/FullDecay.lean`](../Nematic/FullDecay.lean),
  [`Nematic/SpinDecay.lean`](../Nematic/SpinDecay.lean)). Finally, applying
  bond reflection to the skew-symmetric spin components yields
  $`2 \lvert \omega((a \cdot \mathbf{S})_x (b \cdot \mathbf{S})_{\theta y}) \rvert \le D(\theta x - x) + D(\theta y - y)`$
  ([`Nematic/SpinTrace.lean`](../Nematic/SpinTrace.lean)), placing the mirror at
  the midpoint gives $5340/(r - 1) \le 5500/r$ for $r > 35$ and $2 \le 5500/r$
  for $2 \le r \le 35$ (`directional_decay`,
  [`Nematic/DirectionalDecay.lean`](../Nematic/DirectionalDecay.lean)).

## 5. Time-zero random loops and macroscopic-loop probabilities

* **Loop representation and zero-temperature cooling.** Writing
  $G = \sum_e [(-J) T_e + (K + J) P_e] = -H - K\lvert E \rvert I$, expanding
  $\mathrm{Tr}(A e^{\beta G})$ in bond-event histories yields independent
  uniform 3-color loop weights $3^{\lvert \mathcal{L}(w) \rvert}$
  ([`Nematic/LoopGeometry.lean`](../Nematic/LoopGeometry.lean)–[`Nematic/LoopSum.lean`](../Nematic/LoopSum.lean)).
  For $Z = N^{-1} \sum_x (E_{00}(x) - I/3)$, color cancellation leaves only
  single-loop terms at orders 2 and 3:
  $`\langle Z^2 \rangle_\beta = \frac{2}{9}\mathbb{E}_\beta\sum_\gamma z_\gamma^2`$
  and $`\langle Z^3 \rangle_\beta = \frac{2}{27}\mathbb{E}_\beta\sum_\gamma z_\gamma^3`$.
  Sending $\beta \to \infty$ on a fixed even torus produces the normalized
  ground-space trace `frozen J K M`, which is rotation-invariant
  ([`Nematic/Cooling.lean`](../Nematic/Cooling.lean),
  [`Nematic/LoopRotation.lean`](../Nematic/LoopRotation.lean)).
* **Uniform window comparison and weighted 13-ray angular quadrature.**
  Finite-volume Gaussian domination bounds the Dirichlet energy of
  $v(x) = \mathrm{Re}\,m(E_{00}(x) F)$ uniformly in torus size, allowing dyadic
  4-fold window scaling to compare full-torus averages to fixed-size square
  windows with error $O(s^{-1/4})$ and no divisibility constraint on torus side
  length ([`Nematic/FiniteGradient.lean`](../Nematic/FiniteGradient.lean)–[`Nematic/ColourLimit.lean`](../Nematic/ColourLimit.lean)).
  Along any locally converging subsequence $\omega$, $\langle Z^q \rangle$
  converges to $\int [p (n_0^2 - 1/3)]^q\,d\mu$. Using `Isotropic ω`,
  [`Nematic/Angular.lean`](../Nematic/Angular.lean) averages over 13 rational
  rays (3 coordinate axes with weight $2/21$, 6 face diagonals with weight
  $8/105$, 4 body diagonals with weight $9/140$) to evaluate the angular
  averages purely algebraically: $4/45$ for $q = 2$ and $16/945$ for $q = 3$.
  Dividing by $2/9$ and $2/27$ yields $2/5$ and $8/35$, and the elementary
  tangent inequality $p^3 - \frac{3}{2} t p^2 + \frac{1}{2} t^3 = (p - t)^2(p + t/2) \ge 0$
  yields $\int p^3\,d\mu \ge (\int p^2\,d\mu)^{3/2}$ (`loop_identities`,
  [`Nematic/LoopTheorem.lean`](../Nematic/LoopTheorem.lean)).
* **Joint second/third moment tail bound.**
  Setting $M = \max_\gamma z_\gamma$, every configuration obeys the single-moment
  bounds $`\sum_\gamma z_\gamma^{q+1} \le \delta^q + (1 - \delta^q)\mathbf{1}_{\{M \ge \delta\}}`$
  ([`Nematic/Visible.lean`](../Nematic/Visible.lean), `observable_bounds`) and
  the stronger joint inequality
  $`\sum_\gamma z_\gamma^3 - \delta \sum_\gamma z_\gamma^2 \le (1 - \delta)\mathbf{1}_{\{M \ge \delta\}}`$
  ([`Nematic/SizeBias.lean`](../Nematic/SizeBias.lean)). Taking expectations at
  finite $(M, \beta)$ and arguing by contradiction against any subsequence
  violating the strict lower bound removes any subsequence restriction on even
  torus sizes, giving `slice_tail` and `large_slice`.

## 6. Coupling-dependent quadrupolar order across $-1/2 \le J/K \le -3/8$

For $K = 1$ and $\eta = 1 + 2J \in [0, 1/4]$, point-group symmetrization
([`Nematic/PointGroup.lean`](../Nematic/PointGroup.lean)) preserves density
minimality and $b_{\mathrm{tensor}}$. Let $c$ and $d$ be the nearest-neighbor
quadrupolar and dipolar bond correlations (`cBond`, `dBond`), so
$\langle T \rangle = 5c - 3d + 1/3$, $\langle P \rangle = 5c + 3d + 1/3$, and
the reduced bond energy gain is $G(\eta) = 5c + 3\eta d$.

* Three certified width-4 strip variational states (`Weave`, `Crossing`,
  `RightBand`) yield three exact rational affine lower bounds on $5c + 3\eta d$.
* At $\eta = 0$ (`EndpointC`) and $\eta = 1/4$ (`EndpointB`), certified integer
  Gram matrices, reflection squares, signed infrared filters with exact lattice
  Green enclosures, and a **shared** list of 2,914 stationary local commutators
  yield upper bounds on $5c$ and $5c + \frac{3}{4}d$ valid for **every**
  minimizer at any $\eta \in [0, 1/4]$, retaining the coupling-dependent
  commutator drift $4\eta R / 2^{90}$ and $(4\eta - 1) R / 2^{90}$.
* Forming the convex combination $(1 - 4\eta)\cdot\text{left} + 4\eta\cdot\text{right}$
  cancels $R$ identically in the same state $\nu$
  ([`Nematic/Span.lean`](../Nematic/Span.lean)), while the five-site star
  bound $5c + 3d \le 7/6$ and two-site exchange bound $5c - 3d \le 2/3$
  ([`Nematic/WireStar.lean`](../Nematic/WireStar.lean)) confine
  $d \in [4/125, 161/1000]$. Strict positivity on three subintervals of
  $[0, 1/4]$ is certified via nonnegative Bernstein decompositions
  ([`Nematic/MainWindow.lean`](../Nematic/MainWindow.lean)), proving
  `refined_order`, `broad_order`, `order_half`, and (independently at
  $\eta = 1/4$ in [`Nematic/Quarter.lean`](../Nematic/Quarter.lean))
  `order_terminal`.

See [docs/Certificates.md](Certificates.md) for all exact certificate
dimensions, integer parameters, Green enclosures, and rational margins.
