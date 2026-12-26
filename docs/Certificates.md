# Finite Certificates and Rational Margins

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module index](Modules.md) · [Verification](Verification.md)

Every numerical coefficient used in proving `order_half`, `order_terminal`,
`broad_order`, and `refined_order` is stored as exact integers inside Lean
source files and checked by Lean's kernel (`decide +kernel` and exact rational
arithmetic). Numerical searches were used offline only to find candidate
tensors, Gram factors, and filter coefficients; no optimizer or floating-point
number is trusted during verification.

## 1. Width-4 variational strip trial states

[`Nematic/QuiltTrial.lean`](../Nematic/QuiltTrial.lean) proves a general
variational lower bound `Nematic.Quilt.Band.lower` for translation-invariant
point-group-symmetrized minimizers at $K = 1$ and $\eta = 1 + 2J \ge 0$.

Each trial state is built from horizontal width-4 strips coupled along vertical
seams by four-spin completely positive trace-preserving maps:

**1. Stationary auxiliary reset (`QuiltReset`, `QuiltTrack`, `QuiltRead`).**
Each column carries four spins split into two halves $s = (s_L, s_R)$
(81 configurations per column). Given a symmetric integer tensor
$T_{a s b} = T_{b s a}$ on a finite auxiliary space and positive integers
$r_a, N$, set

$$
R_{bd} = N r_b \delta_{bd} - \sum_{s, a} r_a T_{a s b} T_{a s d},
\qquad
M = \sum_a r_a^2,
\qquad
Q = \sum_a r_a R_{aa}.
$$

Whenever $R$ is symmetric and diagonally dominant
($\sum_d \lvert R_{bd} \rvert \le 2 R_{bb}$) with $M, Q > 0$, the reset
completion kernel

$$
K_{a s b, c t d}
  = \frac{\sqrt{r_b r_d}}{N \sqrt{r_a r_c}}
    \left(T_{a s b} T_{c t d} + \mathbf{1}_{s = t = 0}\,\frac{R_{ac} R_{bd}}{Q}\right)
$$

is trace-preserving, positive (via an explicit finite Gram form), and leaves
the boundary weights $r_a^2 / M$ invariant at every finite strip length.

**2. Four-spin seam couplers (`QuiltCoupler`, `QuiltSeam`, `QuiltView`).**
For a positive integer $N_g$ and integer matrix $V$ on four spins such that
$R_g = N_g I - V^{\mathsf{T}} V$ is diagonally dominant, the unital
completely positive map $\Phi(A) = (V^{\mathsf{T}} A V + A_{00} R_g)/N_g$
is applied across every seam pairing the right half-column of strip $r$ with
the left half-column of strip $r + 1$.

**3. Exact rational lower bounds (`QuiltPrice`, `QuiltLimit`).**
Averaging over the four vertical shift phases and restricting to square tori
of side $L + 3$ incurs boundary error $O(1/L)$, yielding exact rational
affine lower bounds on the reduced bond gain $G(\eta) = 5c + 3\eta d$ as
$L \to \infty$ (without assuming transfer-matrix spectral gaps or numerical
convergence).

Three independent strip certificates are verified in Lean:

| Strip certificate | Auxiliary dimension | Certified lower bound on $5c + 3\eta d$ (all $\eta \ge 0$) | Active subinterval of $\eta \in [0, 1/4]$ | Lean module |
| --- | ---: | --- | --- | --- |
| `Weave` | 33 | $(7640213987 + 1704874897\,\eta) / 10^{10}$ | $[0,\; 60049/10^6]$ | [`WeaveBound.lean`](../Nematic/WeaveBound.lean) |
| `Crossing` | 33 | $(7630887447 + 1860192287\,\eta) / 10^{10}$ | $[60049/10^6,\; 162101/10^6]$ | [`CrossingBound.lean`](../Nematic/CrossingBound.lean) |
| `RightBand` | 45 | $(7600907576 + 2045138068\,\eta) / 10^{10}$ | $[162101/10^6,\; 1/4]$ | [`RightBandBound.lean`](../Nematic/RightBandBound.lean) |

At the two endpoints, `Weave` gives $G(0) \ge 0.7640213987$ and `RightBand`
gives $G(1/4) \ge 0.8112192093$.

## 2. Certified lattice Green enclosures and signed infrared filters

Let $g(k) = (\cos k_1 + \cos k_2)/2$ and $d\mu = d^2 k / (2\pi)^2$.
[`Nematic/Green.lean`](../Nematic/Green.lean) defines the positive functional
$G(f) = \sum_{i \ge 0} \int (h_{2i} g^{2i} + h_{2i+1} g^{2i+1}) f\,d\mu$ with
$h_j = \binom{2j}{j} / 4^j$, corresponding to integration against
$(1 - g)^{-1/2}$. Using rotated walk coordinates
$a = \lvert x_1 + x_2 \rvert$, $b = \lvert x_1 - x_2 \rvert$, the coefficients
$I_x = G(\cos(k \cdot x)) = \sum_j w_{2j+\delta}$ satisfy an exact two-step
polynomial recurrence ([`Nematic/GreenRatio.lean`](../Nematic/GreenRatio.lean)).
Telescoping rational remainder witnesses $R(m) = P(m)/(B m^d)$ in both signs
$s = \pm 1$ ([`Nematic/GreenCheck.lean`](../Nematic/GreenCheck.lean),
[`Nematic/GreenTail.lean`](../Nematic/GreenTail.lean)) certifies integer
enclosures

$$
v_x \le 10^{12} I_x \le v_x + 1
\qquad (\max(\lvert x_1 \rvert, \lvert x_2 \rvert) < 15)
$$

in [`Nematic/GreenNumbers.lean`](../Nematic/GreenNumbers.lean) (for example,
$1285764496588 \le 10^{12} I_0 \le 1285764496589$). The standalone generator
[`scripts/green.py`](../scripts/green.py) reproduces `GreenNumbers.lean`
byte-for-byte during `scripts/verify.sh`.

For any point-group-symmetrized minimizer, writing
$u = (1 - \eta)(c - d)/2 \ge 0$, $w = (1 + \eta)(c + d)/2 \ge 0$, and
$m(k) = u(1 - g(k)) + w(1 + g(k))$, [`Nematic/Filtered.lean`](../Nematic/Filtered.lean)
proves that for any real cosine polynomial $W$ and nonnegative continuous $R$
satisfying $\sqrt{3 m / 4}\,W \le R$ and $W(0) \le \nu$ ($\nu \ge 0$),

$$
S(W) \le G(R) + \nu B, \qquad B = \frac{b_{\mathrm{tensor}}}{20}.
$$

Choosing finite integer Fourier pairs $(P_i, U_i)$ and setting
$\mathcal{P} = \sum_i \lvert P_i \rvert^2$,
$\mathcal{U} = \sum_i \lvert U_i \rvert^2$,
$\mathcal{C} = \sum_i \mathrm{Re}(P_i \overline{U_i})$,
$W = 16\,\mathcal{C}$, and $R = \mathcal{P} + 48 m\,\mathcal{U}$ satisfies the
pointwise condition identically by completing the square
([`Nematic/MaskWaves.lean`](../Nematic/MaskWaves.lean),
[`Nematic/MaskPrice.lean`](../Nematic/MaskPrice.lean)), converting the infrared
bound into an exact integer inequality via the $10^{12}$-scaled Green
enclosures.

## 3. Endpoint positive forms, shared commutators, and packed radix checks

At each endpoint $\alpha \in \{0, 1/4\}$ (`EndpointC` at $\alpha = 0$ and
`EndpointB` at $\alpha = 1/4$), local positive semidefinite forms (point-group
averaged integer Gram matrices, ordinary squares, and bond-reflection squares)
are combined with the signed infrared filter and a **shared** list of 2,914
stationary local commutators stored in
[`Nematic/EndpointBDrift.lean`](../Nematic/EndpointBDrift.lean) (referenced
directly by [`Nematic/EndpointCDrift.lean`](../Nematic/EndpointCDrift.lean)).

| Certificate parameter | Left endpoint (`EndpointC`, $\alpha = 0$) | Right endpoint (`EndpointB`, $\alpha = 1/4$) |
| --- | ---: | ---: |
| Local color-contraction words (incl. identity) | 3,867 | 5,805 |
| Word counts by support size (2-, 3-, 4-site) | 850, 3,016, 0 | 1,980, 3,344, 480 |
| Point-group orbit representatives | 532 | 797 |
| 32-word blocks (`Part`) and block pairs (`Pair`) | 17, 153 | 25, 325 |
| Six irrep factor row counts | 312, 299, 271, 260, 572, 572 | 397, 378, 348, 328, 734, 734 |
| Shared stationary commutators (`Run`, 13 shards) | 2,914 | 2,914 |
| Residual tolerance bins (`Check`) | 192 bins ($\le 2^{63}$ each) | 384 bins ($\le 2^{67}$ each) |
| Total residual allowance $\delta / 2^{90}$ | $3 / 2097152$ | $3 / 65536$ |

All matrix-unit products across all eight $D_4$ point-group orientations, color
contractions, and residual cancellations are verified in exact packed-radix
integer arithmetic ([`Nematic/Radix.lean`](../Nematic/Radix.lean),
[`Nematic/BatchSlate.lean`](../Nematic/BatchSlate.lean),
[`Nematic/BatchTolerance.lean`](../Nematic/BatchTolerance.lean),
[`Nematic/BeamChain.lean`](../Nematic/BeamChain.lean)). With common denominator
$Q = 2^{90}$ and $L = 10^{12}$, each endpoint produces a valid inequality for
**any** point-group-symmetrized minimizer at any $\eta \in [0, 1/4]$:

$$
5c + 3\alpha d
  \le X_\alpha(\eta)
      + (\eta - \alpha)\left(\lambda_\alpha c + \mu_\alpha d + \frac{4R}{Q}\right),
$$

whenever $B \le W(\eta)/20$, where $R$ is the expectation of the shared
2,914-term commutator difference (dependent on the state $\nu$, with no bound
needed on its sign or magnitude). After exact upward rounding to $10^{-9}$
rationals (already absorbing the residual allowances), the certified
coefficients in [`Nematic/MainWindow.lean`](../Nematic/MainWindow.lean) are:

| Coefficient (multiplied by $10^9$) | Left endpoint ($\alpha = 0$) | Right endpoint ($\alpha = 1/4$) |
| --- | ---: | ---: |
| Constant term of $X_\alpha(\eta)$ | 764,019,078 | 825,338,151 |
| Linear $\eta$ coefficient of $X_\alpha(\eta)$ | −104,265,223 | −81,206,653 |
| Quadratic $\eta^2$ coefficient of $X_\alpha(\eta)$ | 126,931,577 | 98,860,275 |
| Rounded drift $\lambda_\alpha$ | 131,554,287 | 78,105,065 |
| Rounded drift $\mu_\alpha$ | 137,679,365 | 81,253,987 |

## 4. Cancellation of $R$ and Bernstein interpolation margins

At the endpoints themselves, the factor $(\eta - \alpha)$ vanishes identically:

* At $\eta = 0$ ($J/K = -1/2$), `Weave` vs `EndpointC` gives
  $b_{\mathrm{tensor}} \ge 27698259370959192046896487011511858129 / 60608705463147389671827590400000000000 \approx 0.4570013360 > 457/1000$
  (`order_half`).
* At $\eta = 1/4$ ($J/K = -3/8$), `RightBand` vs `EndpointB` gives
  $b_{\mathrm{tensor}} \ge 2383747702263056739775657684273398469 / 188819627216897442255122304000000000000 \approx 0.0126244699 > 631/50000$
  (`order_terminal`).

For interior $\eta \in [0, 1/4]$, taking the convex combination
$(1 - 4\eta) \cdot (\text{left}) + 4\eta \cdot (\text{right})$ cancels
$4R / Q$ identically in the same state $\nu$
([`Nematic/Span.lean`](../Nematic/Span.lean)), leaving the exact drift difference
$(\lambda_0 - \lambda_{1/4}) c + (\mu_0 - \mu_{1/4}) d = (26724611/5 \times 10^8)\,c + (28212689/5 \times 10^8)\,d$.
Using $5c \le G(\eta) - 3\eta d$ (with coefficient $a = 26724611/5 \times 10^8 < 1$)
and the five-site star bound $5c + 3d \le 7/6$ and two-site exchange bound $5c - 3d \le 2/3$
([`Nematic/WireStar.lean`](../Nematic/WireStar.lean)), which together with
`Weave` confine $d \in [4/125, 161/1000]$
([`Nematic/Span.lean`](../Nematic/Span.lean), `dipole_box`), the contradiction
reduces to positivity of an affine function of $d$ at $d = 4/125$ and
$d = 161/1000$. [`Nematic/MainWindow.lean`](../Nematic/MainWindow.lean)
certifies strict positivity (`> 10⁻¹⁰` margin via explicit nonnegative quartic
Bernstein coefficients) across all three subintervals $[0, 60049/10^6]$,
$[60049/10^6, 162101/10^6]$, and $[162101/10^6, 1/4]$.

Independently, [`scripts/margins.py`](../scripts/margins.py) reads the exact
unrounded Lean integers and verifies strictly positive cubic Bernstein margins
on five dyadic subintervals (minimum margin
$\approx 2.321 \times 10^{-6}$ on $[0, 1/16]$; exact fractions recorded in
[`docs/verification/verify.log`](verification/verify.log)).
