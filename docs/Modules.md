# Module Index

[Overview](../README.md) · [Independent specification](../Challenge.lean) · [Proofs](../Solution.lean) · [Proof guide](Proof.md) · [Certificates](Certificates.md) · [Verification](Verification.md)

This dependency-ordered index lists all 1,044 modules under [`Nematic/`](../Nematic/) reachable from [`Solution.lean`](../Solution.lean). Each module appears after all of its direct `Nematic.*` imports; modules shared by several proofs appear in the earliest chapter that requires them. Parallel numerical certificate shards performing the same verification on different integer blocks are grouped together: `EndpointB*` shards certify the right endpoint ($J/K = -3/8$, $\eta = 1/4$), and `EndpointC*` shards certify the left endpoint ($J/K = -1/2$, $\eta = 0$) while referencing the shared stationary commutator list in `EndpointBDrift`.

Counts are computed directly from raw bytes and physical lines by [`scripts/index.py`](../scripts/index.py) and exclude `Challenge.lean`, `Solution.lean`, `Axioms.lean`, and `scripts/Interface.lean`.

| Chapter | Files | Physical lines | Bytes |
| --- | ---: | ---: | ---: |
| Microscopic model and thermodynamic limits | 43 | 7,844 | 329,644 |
| Lattice reflection positivity and infrared bounds | 36 | 3,501 | 135,476 |
| Uniaxial decomposition and spatial-average order laws | 15 | 1,792 | 74,106 |
| Local excitation compression and optical spin transport | 46 | 4,641 | 183,410 |
| Infinite-volume reflection and real-space dipole decay | 75 | 6,753 | 256,893 |
| Time-zero random-loop moments and macroscopic-loop tails | 24 | 2,191 | 87,182 |
| Certified lattice Green integrals and signed filters | 31 | 4,381 | 273,798 |
| Color-contraction diagrams and point-group orbits | 26 | 2,859 | 108,251 |
| Packed radix arithmetic and batch verification | 26 | 2,546 | 91,537 |
| Stationary commutators and residual budgets | 16 | 1,619 | 60,741 |
| Width-4 variational strip trial states | 53 | 4,837 | 21,253,748 |
| Coupling-dependent order bounds across the closed interval | 653 | 56,667 | 327,883,014 |
| Total | 1,044 | 99,631 | 350,737,800 |

## Microscopic model and thermodynamic limits

* [Model](../Nematic/Model.lean) — Spin one in the Cartesian basis
* [Local](../Nematic/Local.lean) — States, restrictions and matrix units
* [Algebra](../Nematic/Algebra.lean) — Cartesian spin-one algebra and the exact BLBQ bond
* [Ground](../Nematic/Ground.lean) — Variational principle on arbitrary finite graphs and compactness
* [Panel](../Nematic/Panel.lean) — Colour configurations, density kernels and the two elementary transitions
* [Torus](../Nematic/Torus.lean) — Square tori, local limits and the variational pressure
* [Thermodynamics](../Nematic/Thermodynamics.lean) — Energy density against all translation-invariant competitors
* [Perron](../Nematic/Perron.lean) — Nonnegative amplitudes and translation invariance without a simplicity assumption
* [Kernel](../Nematic/Kernel.lean) — Quadrupole averages and the thermodynamic Bragg intensity
* [Bragg](../Nematic/Bragg.lean) — Square means attain the infimum over all windows
* [Comparison](../Nematic/Comparison.lean) — Local changes of the configuration law and phase estimates
* [Cost](../Nematic/Cost.lean) — Variational cost of a single change on a finite graph
* [Walk](../Nematic/Walk.lean) — Phase alignment along finite sequences of local changes
* [Paths](../Nematic/Paths.lean) — Connected paths, pair conversions and three-site cycles
* [Signs](../Nematic/Signs.lean) — Signs of parity-preserving probes in a local limit
* [Rotation](../Nematic/Rotation.lean) — Common real changes of Cartesian basis
* [Remote](../Nematic/Remote.lean) — Joint moments with a common point at infinity
* [Push](../Nematic/Push.lean) — Linear tests of joint moments
* [Slab](../Nematic/Slab.lean) — Passing locality and all rotated signs to closed convex hulls
* [Rays](../Nematic/Rays.lean) — Closed cones and splitting at extreme joint states
* [Splitting](../Nematic/Splitting.lean) — Factorization of central tests at extreme points
* [Factor](../Nematic/Factor.lean) — Matrix units are spanned by Hermitian involutions
* [Orientation](../Nematic/Orientation.lean) — Real diagonalization forced by the two-site sign
* [Tilt](../Nematic/Tilt.lean) — A three-axis rotation detecting unequal lower eigenvalues
* [Form](../Nematic/Form.lean) — The shifted energy form and local unitary cost
* [Cancellation](../Nematic/Cancellation.lean) — Cancellation for disjoint perturbations and degree bounds
* [TestCost](../Nematic/TestCost.lean) — Vanishing energy cost for a mean of distant tests
* [Sampling](../Nematic/Sampling.lean) — Approximating iterated limits with equally weighted finite samples
* [TestEval](../Nematic/TestEval.lean) — Evaluation of filtered states on disjoint words
* [Reach](../Nematic/Reach.lean) — Limits with asymptotically zero total excitation energy
* [Condition](../Nematic/Condition.lean) — Conditioning a graph limit by a Hermitian test at infinity
* [Axis](../Nematic/Axis.lean) — Joint uniaxial law for every escaping ultrafilter
* [Dipole](../Nematic/Dipole.lean) — No dipole insertion between arbitrary local operators
* [Positive](../Nematic/Positive.lean) — Positive functionals and remote projection tests
* [Selector](../Nematic/Selector.lean) — Positive maps dominated by the identity and simultaneous tests
* [Selected](../Nematic/Selected.lean) — Joint law under positive conditioning of a fixed state
* [Packing](../Nematic/Packing.lean) — Separated translates of an arbitrary finite region on even tori
* [Batch](../Nematic/Batch.lean) — Simultaneous probability mixing on pairwise disjoint edges
* [BatchScore](../Nematic/BatchScore.lean) — Bounding the joint improvement by the energy deficit
* [Penalty](../Nematic/Penalty.lean) — Uniform cost of a negative parity-preserving test
* [Deficit](../Nematic/Deficit.lean) — The torus deficit per packed cell and finite penalty inequalities
* [Translation](../Nematic/Translation.lean) — Rotating local tests and translating selections
* [Density](../Nematic/Density.lean) — Dipole selection for every invariant energy-density minimizer

## Lattice reflection positivity and infrared bounds

* [CompletionC](../Nematic/CompletionC.lean) — Complex positive block completion and the two reflected purifications
* [CrossBound](../Nematic/CrossBound.lean) — Reflection pays the squared difference of real marginal expectations
* [Split](../Nematic/Split.lean) — Two halves in the Cartesian basis
* [ReflectUnit](../Nematic/ReflectUnit.lean) — Action of Cartesian matrix units across a reflection plane
* [MirrorCost](../Nematic/MirrorCost.lean) — The BLBQ gain pays for all real one-site gradients
* [MirrorLine](../Nematic/MirrorLine.lean) — Bond-centered reflection on either axis of the even square torus
* [ReflectLoss](../Nematic/ReflectLoss.lean) — Pairwise control of bond costs under torus reflection
* [ReflectTotal](../Nematic/ReflectTotal.lean) — Gaussian domination from the two-stage minimum on the full sphere
* [Gaussian](../Nematic/Gaussian.lean) — Finite-volume Gaussian domination for the spin-one model
* [Instrument](../Nematic/Instrument.lean) — Two-outcome local measurements and their conditional fields
* [Quiet](../Nematic/Quiet.lean) — Locality of the change in energy including an outcome-dependent field
* [Measure](../Nematic/Measure.lean) — Summing the conditional variational inequalities without independence
* [Placement](../Nematic/Placement.lean) — Packing local protocols and taking the thermodynamic limit first
* [Weak](../Nematic/Weak.lean) — Exactly normalized rational weak measurements
* [Source](../Nematic/Source.lean) — Sum and difference of the two outcomes, including the energy cost
* [Perturb](../Nematic/Perturb.lean) — Exact extraction of the quadratic coefficient
* [FirstMoment](../Nematic/FirstMoment.lean) — Local susceptibility bound for all minimizing states
* [Frame](../Nematic/Frame.lean) — Quadrupole frame and the exchange and pair operators
* [Between](../Nematic/Between.lean) — Symmetric probes on one end of a bond
* [Kick](../Nematic/Kick.lean) — Double commutators and cancellation of probes away from the bond
* [Excitation](../Nematic/Excitation.lean) — The two parity channels in the quadrupolar double commutator
* [Correlation](../Nematic/Correlation.lean) — The normalized tensor and the two bond correlations
* [BondMoment](../Nematic/BondMoment.lean) — Evaluating the first moment in terms of the two static correlations
* [TensorBound](../Nematic/TensorBound.lean) — Local infrared bound for the full tensor, without rotational invariance
* [Envelope](../Nematic/Envelope.lean) — Oriented edges meeting the support of a finitely supported field
* [KernelBound](../Nematic/KernelBound.lean) — Summation by parts and the translation-invariant kernels
* [Static](../Nematic/Static.lean) — Positivity of the static structure factor and its lattice Laplacian
* [Zone](../Nematic/Zone.lean) — Dual torus and its real harmonics
* [Functional](../Nematic/Functional.lean) — Positive averages on the dual torus and their weak limits
* [Grid](../Nematic/Grid.lean) — The constant Fourier coefficient as an average over finite wave-number grids
* [Overlap](../Nematic/Overlap.lean) — Overlap fractions for square cutoffs
* [Fejer](../Nematic/Fejer.lean) — Positive Fejér sums and exact recovery of the local moments
* [Plane](../Nematic/Plane.lean) — Sine and cosine tests and the exact boundary factors
* [Infrared](../Nematic/Infrared.lean) — The thermodynamic infrared inequality tested off or at zero momentum
* [Harmonic](../Nematic/Harmonic.lean) — Static and Laplacian moments on real Fourier polynomials
* [Detection](../Nematic/Detection.lean) — Detection of the zero mode by all nonempty finite windows

## Uniaxial decomposition and spatial-average order laws

* [OrderMean](../Nematic/OrderMean.lean) — An invariant spatial mean with the square-window normalization
* [OrderLift](../Nematic/OrderLift.lean) — Joint local and translation-invariant order moments
* [OrderFace](../Nematic/OrderFace.lean) — The minimum-energy face is stable under conditioning on the order
* [OrderAxis](../Nematic/OrderAxis.lean) — Uniaxial components with the same energy density and site means
* [OrderLaw](../Nematic/OrderLaw.lean) — Probability law of the unoriented axis and strength
* [OrderTensor](../Nematic/OrderTensor.lean) — Tensor intensity and the second moment of the axis strength
* [OrderRotation](../Nematic/OrderRotation.lean) — Equivariance of the joint order law at every degree
* [RootPoly](../Nematic/RootPoly.lean) — A finite binomial envelope for the square-root singularity
* [Singularity](../Nematic/Singularity.lean) — Odd truncations dominate the regularized kernel on the whole Brillouin zone
* [Walks](../Nematic/Walks.lean) — Exact Fourier moments by rotating the square-lattice walk
* [Remainder](../Nematic/Remainder.lean) — Explicit telescoping remainders for the two infrared moments
* [Tangent](../Nematic/Tangent.lean) — An affine upper bound in the two independent bond responses
* [Budget](../Nematic/Budget.lean) — Linear infrared budget and a lower bound for the tensor intensity
* [Mirror](../Nematic/Mirror.lean) — Averaging a state with its reflection preserves the Bragg intensity
* [PointGroup](../Nematic/PointGroup.lean) — Square symmetrization without any symmetry assumption on the given state

## Local excitation compression and optical spin transport

* [Products](../Nematic/Products.lean) — Products of exchanges and pair projectors in the local algebra
* [Stationary](../Nematic/Stationary.lean) — Stationarity of local expectations in a density minimizer
* [Compression](../Nematic/Compression.lean) — Finite sections of the ground-state excitation form
* [LocalSpectral](../Nematic/LocalSpectral.lean) — Compression from stationarity and the susceptibility inequality
* [LightCone](../Nematic/LightCone.lean) — Finite sections and the exact range of individual commutators
* [BondExpansion](../Nematic/BondExpansion.lean) — Matrix-unit expansion on just the bonds touching a word
* [Iterates](../Nematic/Iterates.lean) — Factorial bounds and exact stabilisation of Heisenberg iterates
* [CommKernel](../Nematic/CommKernel.lean) — Local commutator kernels on the infinite lattice
* [Conservation](../Nematic/Conservation.lean) — On-site rotations and annihilation of the constant Fourier mode
* [KuboProducts](../Nematic/KuboProducts.lean) — A polynomial envelope for a resolvent approximation
* [KuboApproximation](../Nematic/KuboApproximation.lean) — Approximating the positive-frequency kernel by polynomials
* [KuboMomentLimits](../Nematic/KuboMomentLimits.lean) — Determination of positive-frequency responses by even moments
* [KuboCompactSpectra](../Nematic/KuboCompactSpectra.lean) — Weak compactness of positive spectra
* [KuboAtom](../Nematic/KuboAtom.lean) — The zero-frequency atom
* [KuboWard](../Nematic/KuboWard.lean) — Ward inequality for the exact finite compression, including zero modes
* [MomentMatch](../Nematic/MomentMatch.lean) — Identification of the oscillator-strength moments by commutators
* [Probes](../Nematic/Probes.lean) — Finite test functions and recovery of every fixed moment
* [FieldAlgebra](../Nematic/FieldAlgebra.lean) — A local polynomial calculus for lattice currents
* [Growth](../Nematic/Growth.lean) — A common determinacy estimate for window, plane-wave and optical moments
* [Windows](../Nematic/Windows.lean) — Two real probes and the square-window Fourier limit
* [FieldKernel](../Nematic/FieldKernel.lean) — Translation-covariant kernels and finite support of local commutators
* [Pairing](../Nematic/Pairing.lean) — Weighted spatial sums of exact local commutators
* [LatticeSource](../Nematic/LatticeSource.lean) — Discrete integration by parts without boundary assumptions on the state
* [Continuity](../Nematic/Continuity.lean) — Microscopic continuity equation on every finite section
* [OpticalMoments](../Nematic/OpticalMoments.lean) — Ordered limits of the microscopic even moments
* [DivPair](../Nematic/DivPair.lean) — Summation by parts for the current divergence
* [CurrentMoment](../Nematic/CurrentMoment.lean) — The current moment sequence is precisely the shifted optical one
* [Diamagnetic](../Nematic/Diamagnetic.lean) — The contact term from the same nearest-neighbour Hamiltonian
* [Optical](../Nematic/Optical.lean) — Existence, spectral representation and uniqueness of the ordered optical limit
* [ShiftResponse](../Nematic/ShiftResponse.lean) — The shifted moment response equals the positive-frequency current correction
* [UniformCurrent](../Nematic/UniformCurrent.lean) — Zero-momentum Kubo formula including the diamagnetic contact
* [LapKernel](../Nematic/LapKernel.lean) — Moving lattice differences to either argument of the commutator kernel
* [Contact](../Nematic/Contact.lean) — The exact commutator contact of the quadrupolar source
* [SpinAxis](../Nematic/SpinAxis.lean) — The infinitesimal rotation of a uniaxial density
* [LapSymbol](../Nematic/LapSymbol.lean) — Symbols of the contact term and the excitation error
* [WindowWard](../Nematic/WindowWard.lean) — Window Ward bound for arbitrary real symmetric sources
* [WardBound](../Nematic/WardBound.lean) — A source inequality at every positive imaginary frequency
* [AxisSource](../Nematic/AxisSource.lean) — Optimising the matrix source before returning to the mixture
* [MixWard](../Nematic/MixWard.lean) — Passing one-sided frequency tests through the closed convex hull
* [Drude](../Nematic/Drude.lean) — Directional Drude bound in the original mixture and the spin sum rule
* [IsotropicDrude](../Nematic/IsotropicDrude.lean) — The optical constant of a rotation-invariant ground state
* [Transport](../Nematic/Transport.lean) — Optical spin response of all translation-invariant density minimizers
* [OpticalFormula](../Nematic/OpticalFormula.lean) — The ordered optical density limit equals the uniform-current response
* [InvariantPair](../Nematic/InvariantPair.lean) — The fourth-order invariant tensor in three real dimensions
* [Component](../Nematic/Component.lean) — Normalized quadrupolar components carry equal intensity
* [AxisPair](../Nematic/AxisPair.lean) — Two nonparallel spin probes in an arbitrary translation-invariant minimum

## Infinite-volume reflection and real-space dipole decay

* [SwapSign](../Nematic/SwapSign.lean) — The swapped two-letter word follows a lattice transposition
* [ExtremeFace](../Nematic/ExtremeFace.lean) — Conditioning an extreme minimum leaves its local state invariant
* [SpinFrame](../Nematic/SpinFrame.lean) — Choice of spin frame before passing to the limit
* [Evolution](../Nematic/Evolution.lean) — Time evolution in a finite system and a differential comparison
* [Signal](../Nematic/Signal.lean) — Lieb–Robinson estimate for a graph of overlapping interactions
* [SpinNorm](../Nematic/SpinNorm.lean) — Operator bounds on the spin-one bonds
* [ModeNorm](../Nematic/ModeNorm.lean) — Every spectral coordinate is linear and the mode map is contractive
* [EdgeWeights](../Nematic/EdgeWeights.lean) — Exponential edge weights and the boundary of a finite square
* [GridSignal](../Nematic/GridSignal.lean) — Applying the interaction graph estimate to truncated square dynamics
* [Truncation](../Nematic/Truncation.lean) — Error of truncating the dynamics at the edge of a square
* [ModeWave](../Nematic/ModeWave.lean) — Comparison of a spectral section with the truncated Heisenberg evolution
* [ModeSine](../Nematic/ModeSine.lean) — Small sine transforms for distant commuting probes
* [SineFilter](../Nematic/SineFilter.lean) — A finite sine filter with explicit control at small and large energies
* [LowPass](../Nematic/LowPass.lean) — Replacing the equal-time correlations by their low energy parts
* [WeightedBond](../Nematic/WeightedBond.lean) — Multiplicative site weights in the zero-temperature reflection comparison
* [WeightedCut](../Nematic/WeightedCut.lean) — Reflection and duplication of a weighted coupling on the torus
* [WeightedTotal](../Nematic/WeightedTotal.lean) — Extremal weights and the strict duplication argument
* [WeightedPrice](../Nematic/WeightedPrice.lean) — Weighted torus pressure from the microscopic Hamiltonian
* [WeightedEmbedding](../Nematic/WeightedEmbedding.lean) — Embedding an arbitrary finite weighted patch into large tori
* [MirrorRadius](../Nematic/MirrorRadius.lean) — Square cutoffs of vanishing Dirichlet cost around a bond reflection
* [MirrorCapacity](../Nematic/MirrorCapacity.lean) — A quantitative two-dimensional capacity estimate by disjoint square annuli
* [Gradient](../Nematic/Gradient.lean) — Dual spectral profiles and their lattice gradients
* [GradientCap](../Nematic/GradientCap.lean) — Taking the cutoff to infinity in the dual Dirichlet estimate
* [ProbePower](../Nematic/ProbePower.lean) — A volume bound for the energy carried by a sum of probes
* [Translate](../Nematic/Translate.lean) — Translation of finite windows in the dual gradient estimate
* [WindowVariance](../Nematic/WindowVariance.lean) — Comparison of the variances of a window and two adjacent copies
* [Rectangles](../Nematic/Rectangles.lean) — Dyadic growth of square and rectangular windows
* [ClearAxis](../Nematic/ClearAxis.lean) — Vanishing square means in the off-diagonal channels
* [CrossNorm](../Nematic/CrossNorm.lean) — Off-diagonal real probes have operator norm at most one
* [MirrorRoom](../Nematic/MirrorRoom.lean) — An exhaustion symmetric about the bond plane between columns minus one and zero
* [MirrorForm](../Nematic/MirrorForm.lean) — Real quadratic forms for the reflection argument
* [MirrorGap](../Nematic/MirrorGap.lean) — A positive energy form with reflection-positive couplings
* [MirrorJordan](../Nematic/MirrorJordan.lean) — Positive and negative parts of a small perturbation of the reflected wave
* [MirrorBounds](../Nematic/MirrorBounds.lean) — Uniform bounds and vanishing quadratic forms along growing finite cuts
* [MirrorFamily](../Nematic/MirrorFamily.lean) — Uniformly bounded left and right operations
* [MirrorStep](../Nematic/MirrorStep.lean) — Vanishing overlap survives each active crossing in the limit
* [MirrorMove](../Nematic/MirrorMove.lean) — Commuting a left observable through the energy form
* [MirrorSurface](../Nematic/MirrorSurface.lean) — Finite boundary contributions to a commutator
* [MirrorActions](../Nematic/MirrorActions.lean) — Local actions preserve a uniform bound on excitation energy
* [MirrorNull](../Nematic/MirrorNull.lean) — The null space of the limiting reflected kernel
* [MirrorStationarity](../Nematic/MirrorStationarity.lean) — Null-space stability under the internal commutator
* [MirrorAlgebra](../Nematic/MirrorAlgebra.lean) — Local algebra and propagation through the internal generator
* [MirrorSpin](../Nematic/MirrorSpin.lean) — Extracting single-site matrix units through a weakly coupled bond
* [MirrorColumn](../Nematic/MirrorColumn.lean) — Successive columns of the square half-plane
* [MirrorSpread](../Nematic/MirrorSpread.lean) — The internal generator spreads null multipliers to the entire half-plane
* [MirrorBlocks](../Nematic/MirrorBlocks.lean) — Two copies on each side of a reflection plane
* [MirrorDouble](../Nematic/MirrorDouble.lean) — Amplifying a two-sided energy form and comparing a wave with its positive parts
* [MirrorTest](../Nematic/MirrorTest.lean) — Approximate reflection inequalities without a symmetry hypothesis on the wave
* [RoomGap](../Nematic/RoomGap.lean) — Total weighted excitation tends to zero in a density minimizer
* [RoomSelection](../Nematic/RoomSelection.lean) — Selecting near-minimal pure vectors for a fixed local test
* [RoomEdges](../Nematic/RoomEdges.lean) — Accounting for undirected nearest neighbours in the cut rectangle
* [HalfGain](../Nematic/HalfGain.lean) — Weighted interactions on each open half-box
* [RoomWall](../Nematic/RoomWall.lean) — Decomposition of the crossing interaction into signed matrix units
* [RoomForm](../Nematic/RoomForm.lean) — The concrete positive form agrees with the pure weighted gap
* [RoomPoint](../Nematic/RoomPoint.lean) — Identification of the local commutator with the four incident links
* [RoomIncident](../Nematic/RoomIncident.lean) — Evaluation of incident links by eventual inclusion in the half-box
* [RoomSquare](../Nematic/RoomSquare.lean) — The boundary channels and differential of the amplified square lattice
* [RoomWord](../Nematic/RoomWord.lean) — Lifting arbitrary ordered words into the reflected box
* [RoomPacket](../Nematic/RoomPacket.lean) — Real linear tests of the reflection inequality
* [ReflectionLaw](../Nematic/ReflectionLaw.lean) — Bond reflection positivity for all translation invariant minimizers
* [ReflectedSpin](../Nematic/ReflectedSpin.lean) — Reading the spin correlation in a bond-reflected state
* [ReflectedAxis](../Nematic/ReflectedAxis.lean) — Reduction of all displacements to shorter odd axial separations
* [Majorant](../Nematic/Majorant.lean) — Domination by three quadrupolar channels in a common frame
* [Thicken](../Nematic/Thicken.lean) — Dual cost of widening a line segment
* [Weights](../Nematic/Weights.lean) — Weighted channel estimates for the finite low pass
* [LineAverage](../Nematic/LineAverage.lean) — A bound on the low energy content of a line segment
* [TimeCut](../Nematic/TimeCut.lean) — Finite propagation error at the chosen aspect ratio
* [Separated](../Nematic/Separated.lean) — Covariance of two separated segments
* [Counting](../Nematic/Counting.lean) — Pairing adjacent sites on the far line
* [SpinDot](../Nematic/SpinDot.lean) — The complex physical spin dot product and its local bound
* [FullDecay](../Nematic/FullDecay.lean) — Inverse-distance decay on the entire minimizing face
* [SpinDecay](../Nematic/SpinDecay.lean) — Explicit decay of the physical spin correlation at arbitrary coupling ratio
* [SpinPairs](../Nematic/SpinPairs.lean) — Two arbitrary spin directions and single-axis packets
* [SpinTrace](../Nematic/SpinTrace.lean) — Bounding an arbitrary component by the spin trace
* [DirectionalDecay](../Nematic/DirectionalDecay.lean) — Uniform bounds for spin correlations along two independent axes

## Time-zero random-loop moments and macroscopic-loop tails

* [FiniteGradient](../Nematic/FiniteGradient.lean) — A gradient bound without inversion of the torus Laplacian
* [FiniteWindow](../Nematic/FiniteWindow.lean) — Control of translations of square means by their excitation cost
* [WindowShift](../Nematic/WindowShift.lean) — Translations of a square test and the variance of the difference
* [WindowScale](../Nematic/WindowScale.lean) — Uniform passage from windows to the full torus
* [WindowWords](../Nematic/WindowWords.lean) — Insertion of any number of zero-mode colour projectors
* [LoopGeometry](../Nematic/LoopGeometry.lean) — Closed space-time wiring and the zero-time slice
* [LoopColours](../Nematic/LoopColours.lean) — Independent three-colour sums on each connected component
* [LoopSlice](../Nematic/LoopSlice.lean) — Time-zero occupation powers from a diagonal one-colour probe
* [LoopPaths](../Nematic/LoopPaths.lean) — Trace of a word of crossings and bars as a sum over closed paths
* [LoopTransfer](../Nematic/LoopTransfer.lean) — Loop transfer matrices from the microscopic bilinear-biquadratic Hamiltonian
* [EigenTrace](../Nematic/EigenTrace.lean) — Spectral trace formulas with no simplicity hypothesis on eigenvalues
* [GroundTrace](../Nematic/GroundTrace.lean) — The full ground projection at fixed finite volume
* [Cooling](../Nematic/Cooling.lean) — Power series, positive partition function and cooling in fixed volume
* [LoopSum](../Nematic/LoopSum.lean) — Exact time-zero loop expectations at finite and zero temperature
* [LoopRotation](../Nematic/LoopRotation.lean) — Exact rotation symmetry for the cooling prescription
* [WindowLimit](../Nematic/WindowLimit.lean) — The full-volume mean converges to the central order observable
* [ColourLimit](../Nematic/ColourLimit.lean) — Centred slice moments as central order moments
* [Angular](../Nematic/Angular.lean) — An exact finite angular average for the quadratic and cubic moments
* [Frozen](../Nematic/Frozen.lean) — Local states defined by the same closed-history trace as the loop law
* [LoopTheorem](../Nematic/LoopTheorem.lean) — Macroscopic time-zero loop moments: cooling before the thermodynamic limit
* [Visible](../Nematic/Visible.lean) — Probability of occupying a macroscopic fraction at time zero
* [Intensity](../Nematic/Intensity.lean) — Connecting the strengthened estimate to the original interval claim
* [Observable](../Nematic/Observable.lean) — Unconditional observable consequences of a Bragg bound
* [SizeBias](../Nematic/SizeBias.lean) — The same-loop second and third moments control the size of the largest loop

## Certified lattice Green integrals and signed filters

* [Green](../Nematic/Green.lean) — A finite positive functional for the inverse square-root lattice kernel
* [SignedSpectrum](../Nematic/SignedSpectrum.lean) — Fourier moments for signed, not necessarily even, local correlations
* [FiniteSeries](../Nematic/FiniteSeries.lean) — Finite-range commutators, the exact boundary factor and the lattice Laplacian
* [CrossCap](../Nematic/CrossCap.lean) — A two-field infrared estimate for a signed cross correlation
* [CrossWindow](../Nematic/CrossWindow.lean) — Signed infrared estimate with a finite-window subtraction
* [GramFields](../Nematic/GramFields.lean) — Static and first-moment forms of arbitrary local polynomials
* [DriftFields](../Nematic/DriftFields.lean) — Lattice derivatives in static and dynamical cross correlations
* [Packet](../Nematic/Packet.lean) — Superposition of translated probes in the source and its Dirichlet norm
* [PacketWindow](../Nematic/PacketWindow.lean) — Microscopic realization of the signed infrared test on a minimizing state
* [GramAtom](../Nematic/GramAtom.lean) — The spatial atom of any pair of local probes
* [PacketZero](../Nematic/PacketZero.lean) — Removing the zero frequency in translated source estimates
* [Filtered](../Nematic/Filtered.lean) — Signed Fourier masks and the atom at zero
* [MaskWaves](../Nematic/MaskWaves.lean) — Real and imaginary parts of finitely supported test filters
* [MaskTest](../Nematic/MaskTest.lean) — Combining several pairs of masks before using the infrared inequality
* [Radix](../Nematic/Radix.lean) — Packed integer columns with a proved bound for every digit
* [RadixSelect](../Nematic/RadixSelect.lean) — Extraction, tag comparison and multiplexing of bounded lanes
* [RadixSwap](../Nematic/RadixSwap.lean) — Simultaneous transpositions of disjoint pairs of lanes
* [RadixSpread](../Nematic/RadixSpread.lean) — Bit spreading for columns of short integers and control masks
* [RadixScan](../Nematic/RadixScan.lean) — Parallel prefix sums and a conservation check for keyed coefficients
* [RadixLedger](../Nematic/RadixLedger.lean) — Equality of signed linear combinations by routing and prefix summation
* [RadixOuter](../Nematic/RadixOuter.lean) — Signed radix evaluation and two-dimensional addressing
* [MaskCode](../Nematic/MaskCode.lean) — Injective positional evaluations of signed two-dimensional masks
* [MaskProduct](../Nematic/MaskProduct.lean) — Checking full correlations with one multiplication per pair of filters
* [GreenRatio](../Nematic/GreenRatio.lean) — Exact two-step recurrence for arbitrary Green coefficients
* [GreenTail](../Nematic/GreenTail.lean) — Two-sided Green bounds by telescoping hypergeometric tails
* [TailPolynomial](../Nematic/TailPolynomial.lean) — Coefficientwise certificates for rational upper and lower envelopes
* [GreenCheck](../Nematic/GreenCheck.lean) — Certification of a rational approximation on the entire unbounded tail
* [GreenWalk](../Nematic/GreenWalk.lean) — Integer receipts for arbitrary harmonics on the Brillouin torus
* [GreenTable](../Nematic/GreenTable.lean) — An error of at most one integer unit, including rotations and reflections
* [GreenNumbers](../Nematic/GreenNumbers.lean) — Integer enclosures of square-lattice moments
* [MaskPrice](../Nematic/MaskPrice.lean) — One-sided integer prices for the constant and the two bond coefficients

## Color-contraction diagrams and point-group orbits

* [WireWords](../Nematic/WireWords.lean) — Elementary contractions of coloured words, with arbitrary spectators
* [WireSum](../Nematic/WireSum.lean) — Summing free colours and eliminating a Kronecker delta
* [WireFuse](../Nematic/WireFuse.lean) — Joining incident legs in a diagram of matrix units
* [WireTrace](../Nematic/WireTrace.lean) — Eliminating trivial summations, traces and closed colour loops
* [WireCheck](../Nematic/WireCheck.lean) — Exact reduction receipts for translated and reflected colour diagrams
* [WireGram](../Nematic/WireGram.lean) — Positive Gram kernels with arbitrary shared spin indices
* [WireStar](../Nematic/WireStar.lean) — Exchange and singlet projections on the nearest-neighbour star
* [ChainForce](../Nematic/ChainForce.lean) — Forces of invariant words on an arbitrary finite stencil
* [RadixPanel](../Nematic/RadixPanel.lean) — Combining tables of different lengths and checking their sums
* [RadixCancel](../Nematic/RadixCancel.lean) — Opposite signs, exact cancellation and padding
* [BatchCash](../Nematic/BatchCash.lean) — Short lists of explicit coefficients for the final inequality
* [BatchData](../Nematic/BatchData.lean) — Constant-width simultaneous operations on finite tables
* [BatchInsert](../Nematic/BatchInsert.lean) — Rowwise reduction of ordered lists of matrix units
* [BatchFuse](../Nematic/BatchFuse.lean) — Simultaneous fusions with checked colour identifications
* [BatchTrace](../Nematic/BatchTrace.lean) — Parallel elimination of unused colours and diagonal traces
* [BatchClose](../Nematic/BatchClose.lean) — Simultaneous sum rules for diagrams of different lengths
* [BatchMotion](../Nematic/BatchMotion.lean) — Translations, reflections and adjoints on tables of diagrams
* [BatchCheck](../Nematic/BatchCheck.lean) — Evaluation identity for simultaneous diagram receipts
* [RadixSquare](../Nematic/RadixSquare.lean) — Exact positive semidefinite blocks from packed integer factors
* [BatchPack](../Nematic/BatchPack.lean) — Encoding the surviving words as exact integer keys
* [BatchKey](../Nematic/BatchKey.lean) — Decoding integer keys without a normal form assumption
* [WireForce](../Nematic/WireForce.lean) — Reading individual commutators as coloured diagrams
* [WireOrbit](../Nematic/WireOrbit.lean) — Orbits of colour drawings under the eight square isometries
* [WireReflect](../Nematic/WireReflect.lean) — Reflection kernels with arbitrary contractions of shared colour indices
* [WireList](../Nematic/WireList.lean) — Finite integer accounts for all edges meeting a stencil
* [WireRows](../Nematic/WireRows.lean) — The straight and bent stationary rows

## Packed radix arithmetic and batch verification

* [RadixTolerance](../Nematic/RadixTolerance.lean) — A simultaneous tolerance check on the boundary prefixes of runs
* [BatchWeight](../Nematic/BatchWeight.lean) — Signed columns with explicitly tracked size bounds
* [BatchPost](../Nematic/BatchPost.lean) — Posting the reduced diagrams with their signed coefficients
* [BatchGrid](../Nematic/BatchGrid.lean) — Indexing Cartesian products of packed tables
* [BatchPair](../Nematic/BatchPair.lean) — Shared and independent colour sums on two lists of probes
* [BatchGram](../Nematic/BatchGram.lean) — Kernel-checked lower bounds from full arrays of open colour probes
* [BatchFrame](../Nematic/BatchFrame.lean) — Assembling rectangular tiles in a common Gram form
* [BatchOuter](../Nematic/BatchOuter.lean) — Rectangular integer products for unequal numbers of columns
* [BatchTile](../Nematic/BatchTile.lean) — Factored Gram forms split into separately checked panels
* [BatchReflect](../Nematic/BatchReflect.lean) — Parallel evaluation of bond-reflected Gram forms
* [WireRays](../Nematic/WireRays.lean) — Four one-dimensional characters and a planar channel
* [WireCharge](../Nematic/WireCharge.lean) — An invariant Gram charge from one relative motion
* [CrateShape](../Nematic/CrateShape.lean) — Finite tensor layouts with the first index changing fastest
* [CrateOuter](../Nematic/CrateOuter.lean) — Signed tensor products in arbitrary finite dimensions
* [CrateFold](../Nematic/CrateFold.lean) — Column extraction and verified assembly of rectangular tensors
* [CrateTurn](../Nematic/CrateTurn.lean) — Transpose of packed matrices and their contiguous subblocks
* [CrateReverse](../Nematic/CrateReverse.lean) — Reversal of a signed vector by swapping pairs of adjacent blocks
* [CrateDot](../Nematic/CrateDot.lean) — Scalar products from a middle coefficient in a signed convolution
* [CrateSum](../Nematic/CrateSum.lean) — Mixed widths, exact equality checks and universal tests
* [BatchBlend](../Nematic/BatchBlend.lean) — Signed mixtures of six coefficient tables
* [BatchTurn](../Nematic/BatchTurn.lean) — Turning both planar channels with the same diagram
* [BatchOffer](../Nematic/BatchOffer.lean) — Separate checks for the eight relative orientations
* [BatchFee](../Nematic/BatchFee.lean) — Absolute error bounds for the unmatched coefficients
* [BatchRack](../Nematic/BatchRack.lean) — Distributing a ledger over independent finite buckets
* [BatchAudit](../Nematic/BatchAudit.lean) — Independent bounds on the signed residue of each bucket
* [BatchTolerance](../Nematic/BatchTolerance.lean) — A scalar tolerance replaces the vector of small residuals

## Stationary commutators and residual budgets

* [MaskBonds](../Nematic/MaskBonds.lean) — Two-site quadrupoles as integer combinations of diagram keys
* [MaskLimit](../Nematic/MaskLimit.lean) — An affine inequality from the infrared bound and local diagram costs
* [MaskPair](../Nematic/MaskPair.lean) — Reading static and bond-reflected tests with one site per word
* [MaskNorth](../Nematic/MaskNorth.lean) — Exact ledger of ordinary and reflected one-site tests
* [MaskPixel](../Nematic/MaskPixel.lean) — Exact prices for ordinary and reflected short filters
* [MaskLedger](../Nematic/MaskLedger.lean) — Combining a Gram ledger with two affine stationary corrections
* [BeamChain](../Nematic/BeamChain.lean) — Parallel evaluation of products of exchange and contraction matrices
* [BeamBonds](../Nematic/BeamBonds.lean) — Exactly one orientation per bond meeting a finite support
* [BeamPay](../Nematic/BeamPay.lean) — One masked, signed batch of microscopic force terms
* [BeamDeck](../Nematic/BeamDeck.lean) — Contracting a complete family of directed commutators
* [BeamLedger](../Nematic/BeamLedger.lean) — Additional homogeneous stationarity constraints in a positivity certificate
* [BeamWide](../Nematic/BeamWide.lean) — Stationary corrections for keys of length seven
* [BatchSlate](../Nematic/BatchSlate.lean) — One check for all eight relative orientations
* [BatchPress](../Nematic/BatchPress.lean) — Spreading a short column by repeated copies
* [BatchStack](../Nematic/BatchStack.lean) — Reusing padded blocks of columns
* [BatchTriangle](../Nematic/BatchTriangle.lean) — Skipping blocks of zero columns in Gram factors

## Width-4 variational strip trial states

* [CrateBox](../Nematic/CrateBox.lean) — Checked tables of arbitrary bounded integer functions
* [Hidden](../Nematic/Hidden.lean) — Real Gram kernels for finite strips and their hidden boundary
* [Transfer](../Nematic/Transfer.lean) — Tensor products on disjoint sets and the strip transfer identity
* [Channel](../Nematic/Channel.lean) — Normalized stationary column channels and boundary contraction
* [Chain](../Nematic/Chain.lean) — Finite stationary strips with a prescribed two-column marginal
* [Copies](../Nematic/Copies.lean) — Independent copies of a finite state and their mixed moments
* [QuiltTrack](../Nematic/QuiltTrack.lean) — A stationary four-spin transfer with two independently addressable halves
* [Diagonal](../Nematic/Diagonal.lean) — From symmetric diagonal dominance to a real Gram representation
* [Reset](../Nematic/Reset.lean) — Exact completion of a rational strip tensor by a positive reset
* [QuiltReset](../Nematic/QuiltReset.lean) — Reversible integral strip tensor with an exactly stationary completion
* [QuiltCopy](../Nematic/QuiltCopy.lean) — Three consecutive independent strips including the two outer boundaries
* [QuiltChannel](../Nematic/QuiltChannel.lean) — A parallel layer of finite trace-preserving channels
* [QuiltSeam](../Nematic/QuiltSeam.lean) — Seams and their one- and two-block marginals
* [QuiltUnits](../Nematic/QuiltUnits.lean) — Full matrix units split across the two sides of a seam
* [QuiltView](../Nematic/QuiltView.lean) — Four vertical and four horizontal bonds in the joined array
* [QuiltRead](../Nematic/QuiltRead.lean) — Contractions of a reflection-symmetric auxiliary transfer
* [QuiltCoupler](../Nematic/QuiltCoupler.lean) — A contraction on four spins completed by a pure reset
* [QuiltLimit](../Nematic/QuiltLimit.lean) — Periodic boxes, surface cost and variational limit for the joined strips
* [QuiltPrice](../Nematic/QuiltPrice.lean) — Integer evaluation of the eight edges with one common denominator
* [QuiltTrial](../Nematic/QuiltTrial.lean) — A kernel-checkable variational principle for the wider strip
* [QuiltAxes](../Nematic/QuiltAxes.lean) — Spin and half-column layouts and signed diagonal-dominance tests
* [QuiltBank](../Nematic/QuiltBank.lean) — Compressed verification of the two half-column transfer tables
* [QuiltCheck](../Nematic/QuiltCheck.lean) — Separate the transfer matrix checks from the stationary boundary checks
* [QuiltPanels](../Nematic/QuiltPanels.lean) — Nine-by-nine tiles of the one- and two-column density matrices
* [QuiltPort](../Nematic/QuiltPort.lean) — Four-spin seam verification by sparse row selection
* [CrateBilinear](../Nematic/CrateBilinear.lean) — Trace pairings and the two orientations of a four-index contraction
* [QuiltScore](../Nematic/QuiltScore.lean) — Evaluation of the transfer energy by small integer products
* [QuiltCases](../Nematic/QuiltCases.lean) — Stitching separately checked tensor slices
* [RightBandData](../Nematic/RightBandData.lean) — Certified strip tensor, RightBand — Data
* [RightBandChecks](../Nematic/RightBandChecks.lean) — Certified strip tensor, RightBand — Checks
* [QuiltQuick](../Nematic/QuiltQuick.lean) — Blocked evaluation of weighted contractions in a four-row state
* [RightBandBody](../Nematic/RightBandBody.lean) — Certified strip tensor, RightBand — Body
* [RightBandArm0](../Nematic/RightBandArm0.lean) — Certified strip tensor, RightBand — Arm0
* [RightBandArm1](../Nematic/RightBandArm1.lean) — Certified strip tensor, RightBand — Arm1
* [RightBandRow0](../Nematic/RightBandRow0.lean) — Certified strip tensor, RightBand — Row0
* [RightBandRow1](../Nematic/RightBandRow1.lean) — Certified strip tensor, RightBand — Row1
* [RightBandStep0](../Nematic/RightBandStep0.lean) — Certified strip tensor, RightBand — Step0
* [RightBandStep1](../Nematic/RightBandStep1.lean) — Certified strip tensor, RightBand — Step1
* [RightBandStep2](../Nematic/RightBandStep2.lean) — Certified strip tensor, RightBand — Step2
* [RightBandStep3](../Nematic/RightBandStep3.lean) — Certified strip tensor, RightBand — Step3
* [RightBandBound](../Nematic/RightBandBound.lean) — Certified strip tensor, RightBand — Bound
* [WeaveData](../Nematic/WeaveData.lean) — Certified strip tensor, Weave — Data
* [WeaveChecks](../Nematic/WeaveChecks.lean) — Certified strip tensor, Weave — Checks
* [WeaveBody](../Nematic/WeaveBody.lean) — Certified strip tensor, Weave — Body
* [WeaveArm0](../Nematic/WeaveArm0.lean) — Certified strip tensor, Weave — Arm0
* [WeaveArm1](../Nematic/WeaveArm1.lean) — Certified strip tensor, Weave — Arm1
* [WeaveRow0](../Nematic/WeaveRow0.lean) — Certified strip tensor, Weave — Row0
* [WeaveRow1](../Nematic/WeaveRow1.lean) — Certified strip tensor, Weave — Row1
* [WeaveStep0](../Nematic/WeaveStep0.lean) — Certified strip tensor, Weave — Step0
* [WeaveStep1](../Nematic/WeaveStep1.lean) — Certified strip tensor, Weave — Step1
* [WeaveStep2](../Nematic/WeaveStep2.lean) — Certified strip tensor, Weave — Step2
* [WeaveStep3](../Nematic/WeaveStep3.lean) — Certified strip tensor, Weave — Step3
* [WeaveBound](../Nematic/WeaveBound.lean) — Certified strip tensor, Weave — Bound

## Coupling-dependent order bounds across the closed interval

* [West](../Nematic/West.lean) — Bounding the bond correlations on the interval
* [Span](../Nematic/Span.lean) — Interpolating two supporting planes with the difference of the stationary drifts
* [EndpointBAux](../Nematic/EndpointBAux.lean) — Integer notation for the certificate
* Coefficients of local Hamiltonian commutators (13 files)
  * [EndpointBRun0](../Nematic/EndpointBRun0.lean) · [EndpointBRun1](../Nematic/EndpointBRun1.lean) · [EndpointBRun2](../Nematic/EndpointBRun2.lean) · [EndpointBRun3](../Nematic/EndpointBRun3.lean) · [EndpointBRun4](../Nematic/EndpointBRun4.lean) · [EndpointBRun5](../Nematic/EndpointBRun5.lean)
  * [EndpointBRun6](../Nematic/EndpointBRun6.lean) · [EndpointBRun7](../Nematic/EndpointBRun7.lean) · [EndpointBRun8](../Nematic/EndpointBRun8.lean) · [EndpointBRun9](../Nematic/EndpointBRun9.lean) · [EndpointBRun10](../Nematic/EndpointBRun10.lean) · [EndpointBRun11](../Nematic/EndpointBRun11.lean)
  * [EndpointBRun12](../Nematic/EndpointBRun12.lean)
* [EndpointBDrift](../Nematic/EndpointBDrift.lean) — Sum of the stationary corrections
* [EndpointBDims](../Nematic/EndpointBDims.lean) — Multiplicities of the square representations
* Orbit representatives and factors (25 files)
  * [EndpointBPart0](../Nematic/EndpointBPart0.lean) · [EndpointBPart1](../Nematic/EndpointBPart1.lean) · [EndpointBPart2](../Nematic/EndpointBPart2.lean) · [EndpointBPart3](../Nematic/EndpointBPart3.lean) · [EndpointBPart4](../Nematic/EndpointBPart4.lean) · [EndpointBPart5](../Nematic/EndpointBPart5.lean)
  * [EndpointBPart6](../Nematic/EndpointBPart6.lean) · [EndpointBPart7](../Nematic/EndpointBPart7.lean) · [EndpointBPart8](../Nematic/EndpointBPart8.lean) · [EndpointBPart9](../Nematic/EndpointBPart9.lean) · [EndpointBPart10](../Nematic/EndpointBPart10.lean) · [EndpointBPart11](../Nematic/EndpointBPart11.lean)
  * [EndpointBPart12](../Nematic/EndpointBPart12.lean) · [EndpointBPart13](../Nematic/EndpointBPart13.lean) · [EndpointBPart14](../Nematic/EndpointBPart14.lean) · [EndpointBPart15](../Nematic/EndpointBPart15.lean) · [EndpointBPart16](../Nematic/EndpointBPart16.lean) · [EndpointBPart17](../Nematic/EndpointBPart17.lean)
  * [EndpointBPart18](../Nematic/EndpointBPart18.lean) · [EndpointBPart19](../Nematic/EndpointBPart19.lean) · [EndpointBPart20](../Nematic/EndpointBPart20.lean) · [EndpointBPart21](../Nematic/EndpointBPart21.lean) · [EndpointBPart22](../Nematic/EndpointBPart22.lean) · [EndpointBPart23](../Nematic/EndpointBPart23.lean)
  * [EndpointBPart24](../Nematic/EndpointBPart24.lean)
* Eight relative positions of the orbit representatives (325 files)
  * [EndpointBPair0x0](../Nematic/EndpointBPair0x0.lean) · [EndpointBPair0x1](../Nematic/EndpointBPair0x1.lean) · [EndpointBPair1x1](../Nematic/EndpointBPair1x1.lean) · [EndpointBPair0x2](../Nematic/EndpointBPair0x2.lean) · [EndpointBPair1x2](../Nematic/EndpointBPair1x2.lean) · [EndpointBPair2x2](../Nematic/EndpointBPair2x2.lean)
  * [EndpointBPair0x3](../Nematic/EndpointBPair0x3.lean) · [EndpointBPair1x3](../Nematic/EndpointBPair1x3.lean) · [EndpointBPair2x3](../Nematic/EndpointBPair2x3.lean) · [EndpointBPair3x3](../Nematic/EndpointBPair3x3.lean) · [EndpointBPair0x4](../Nematic/EndpointBPair0x4.lean) · [EndpointBPair1x4](../Nematic/EndpointBPair1x4.lean)
  * [EndpointBPair2x4](../Nematic/EndpointBPair2x4.lean) · [EndpointBPair3x4](../Nematic/EndpointBPair3x4.lean) · [EndpointBPair4x4](../Nematic/EndpointBPair4x4.lean) · [EndpointBPair0x5](../Nematic/EndpointBPair0x5.lean) · [EndpointBPair1x5](../Nematic/EndpointBPair1x5.lean) · [EndpointBPair2x5](../Nematic/EndpointBPair2x5.lean)
  * [EndpointBPair3x5](../Nematic/EndpointBPair3x5.lean) · [EndpointBPair4x5](../Nematic/EndpointBPair4x5.lean) · [EndpointBPair5x5](../Nematic/EndpointBPair5x5.lean) · [EndpointBPair0x6](../Nematic/EndpointBPair0x6.lean) · [EndpointBPair1x6](../Nematic/EndpointBPair1x6.lean) · [EndpointBPair2x6](../Nematic/EndpointBPair2x6.lean)
  * [EndpointBPair3x6](../Nematic/EndpointBPair3x6.lean) · [EndpointBPair4x6](../Nematic/EndpointBPair4x6.lean) · [EndpointBPair5x6](../Nematic/EndpointBPair5x6.lean) · [EndpointBPair6x6](../Nematic/EndpointBPair6x6.lean) · [EndpointBPair0x7](../Nematic/EndpointBPair0x7.lean) · [EndpointBPair1x7](../Nematic/EndpointBPair1x7.lean)
  * [EndpointBPair2x7](../Nematic/EndpointBPair2x7.lean) · [EndpointBPair3x7](../Nematic/EndpointBPair3x7.lean) · [EndpointBPair4x7](../Nematic/EndpointBPair4x7.lean) · [EndpointBPair5x7](../Nematic/EndpointBPair5x7.lean) · [EndpointBPair6x7](../Nematic/EndpointBPair6x7.lean) · [EndpointBPair7x7](../Nematic/EndpointBPair7x7.lean)
  * [EndpointBPair0x8](../Nematic/EndpointBPair0x8.lean) · [EndpointBPair1x8](../Nematic/EndpointBPair1x8.lean) · [EndpointBPair2x8](../Nematic/EndpointBPair2x8.lean) · [EndpointBPair3x8](../Nematic/EndpointBPair3x8.lean) · [EndpointBPair4x8](../Nematic/EndpointBPair4x8.lean) · [EndpointBPair5x8](../Nematic/EndpointBPair5x8.lean)
  * [EndpointBPair6x8](../Nematic/EndpointBPair6x8.lean) · [EndpointBPair7x8](../Nematic/EndpointBPair7x8.lean) · [EndpointBPair8x8](../Nematic/EndpointBPair8x8.lean) · [EndpointBPair0x9](../Nematic/EndpointBPair0x9.lean) · [EndpointBPair1x9](../Nematic/EndpointBPair1x9.lean) · [EndpointBPair2x9](../Nematic/EndpointBPair2x9.lean)
  * [EndpointBPair3x9](../Nematic/EndpointBPair3x9.lean) · [EndpointBPair4x9](../Nematic/EndpointBPair4x9.lean) · [EndpointBPair5x9](../Nematic/EndpointBPair5x9.lean) · [EndpointBPair6x9](../Nematic/EndpointBPair6x9.lean) · [EndpointBPair7x9](../Nematic/EndpointBPair7x9.lean) · [EndpointBPair8x9](../Nematic/EndpointBPair8x9.lean)
  * [EndpointBPair9x9](../Nematic/EndpointBPair9x9.lean) · [EndpointBPair0x10](../Nematic/EndpointBPair0x10.lean) · [EndpointBPair1x10](../Nematic/EndpointBPair1x10.lean) · [EndpointBPair2x10](../Nematic/EndpointBPair2x10.lean) · [EndpointBPair3x10](../Nematic/EndpointBPair3x10.lean) · [EndpointBPair4x10](../Nematic/EndpointBPair4x10.lean)
  * [EndpointBPair5x10](../Nematic/EndpointBPair5x10.lean) · [EndpointBPair6x10](../Nematic/EndpointBPair6x10.lean) · [EndpointBPair7x10](../Nematic/EndpointBPair7x10.lean) · [EndpointBPair8x10](../Nematic/EndpointBPair8x10.lean) · [EndpointBPair9x10](../Nematic/EndpointBPair9x10.lean) · [EndpointBPair10x10](../Nematic/EndpointBPair10x10.lean)
  * [EndpointBPair0x11](../Nematic/EndpointBPair0x11.lean) · [EndpointBPair1x11](../Nematic/EndpointBPair1x11.lean) · [EndpointBPair2x11](../Nematic/EndpointBPair2x11.lean) · [EndpointBPair3x11](../Nematic/EndpointBPair3x11.lean) · [EndpointBPair4x11](../Nematic/EndpointBPair4x11.lean) · [EndpointBPair5x11](../Nematic/EndpointBPair5x11.lean)
  * [EndpointBPair6x11](../Nematic/EndpointBPair6x11.lean) · [EndpointBPair7x11](../Nematic/EndpointBPair7x11.lean) · [EndpointBPair8x11](../Nematic/EndpointBPair8x11.lean) · [EndpointBPair9x11](../Nematic/EndpointBPair9x11.lean) · [EndpointBPair10x11](../Nematic/EndpointBPair10x11.lean) · [EndpointBPair11x11](../Nematic/EndpointBPair11x11.lean)
  * [EndpointBPair0x12](../Nematic/EndpointBPair0x12.lean) · [EndpointBPair1x12](../Nematic/EndpointBPair1x12.lean) · [EndpointBPair2x12](../Nematic/EndpointBPair2x12.lean) · [EndpointBPair3x12](../Nematic/EndpointBPair3x12.lean) · [EndpointBPair4x12](../Nematic/EndpointBPair4x12.lean) · [EndpointBPair5x12](../Nematic/EndpointBPair5x12.lean)
  * [EndpointBPair6x12](../Nematic/EndpointBPair6x12.lean) · [EndpointBPair7x12](../Nematic/EndpointBPair7x12.lean) · [EndpointBPair8x12](../Nematic/EndpointBPair8x12.lean) · [EndpointBPair9x12](../Nematic/EndpointBPair9x12.lean) · [EndpointBPair10x12](../Nematic/EndpointBPair10x12.lean) · [EndpointBPair11x12](../Nematic/EndpointBPair11x12.lean)
  * [EndpointBPair12x12](../Nematic/EndpointBPair12x12.lean) · [EndpointBPair0x13](../Nematic/EndpointBPair0x13.lean) · [EndpointBPair1x13](../Nematic/EndpointBPair1x13.lean) · [EndpointBPair2x13](../Nematic/EndpointBPair2x13.lean) · [EndpointBPair3x13](../Nematic/EndpointBPair3x13.lean) · [EndpointBPair4x13](../Nematic/EndpointBPair4x13.lean)
  * [EndpointBPair5x13](../Nematic/EndpointBPair5x13.lean) · [EndpointBPair6x13](../Nematic/EndpointBPair6x13.lean) · [EndpointBPair7x13](../Nematic/EndpointBPair7x13.lean) · [EndpointBPair8x13](../Nematic/EndpointBPair8x13.lean) · [EndpointBPair9x13](../Nematic/EndpointBPair9x13.lean) · [EndpointBPair10x13](../Nematic/EndpointBPair10x13.lean)
  * [EndpointBPair11x13](../Nematic/EndpointBPair11x13.lean) · [EndpointBPair12x13](../Nematic/EndpointBPair12x13.lean) · [EndpointBPair13x13](../Nematic/EndpointBPair13x13.lean) · [EndpointBPair0x14](../Nematic/EndpointBPair0x14.lean) · [EndpointBPair1x14](../Nematic/EndpointBPair1x14.lean) · [EndpointBPair2x14](../Nematic/EndpointBPair2x14.lean)
  * [EndpointBPair3x14](../Nematic/EndpointBPair3x14.lean) · [EndpointBPair4x14](../Nematic/EndpointBPair4x14.lean) · [EndpointBPair5x14](../Nematic/EndpointBPair5x14.lean) · [EndpointBPair6x14](../Nematic/EndpointBPair6x14.lean) · [EndpointBPair7x14](../Nematic/EndpointBPair7x14.lean) · [EndpointBPair8x14](../Nematic/EndpointBPair8x14.lean)
  * [EndpointBPair9x14](../Nematic/EndpointBPair9x14.lean) · [EndpointBPair10x14](../Nematic/EndpointBPair10x14.lean) · [EndpointBPair11x14](../Nematic/EndpointBPair11x14.lean) · [EndpointBPair12x14](../Nematic/EndpointBPair12x14.lean) · [EndpointBPair13x14](../Nematic/EndpointBPair13x14.lean) · [EndpointBPair14x14](../Nematic/EndpointBPair14x14.lean)
  * [EndpointBPair0x15](../Nematic/EndpointBPair0x15.lean) · [EndpointBPair1x15](../Nematic/EndpointBPair1x15.lean) · [EndpointBPair2x15](../Nematic/EndpointBPair2x15.lean) · [EndpointBPair3x15](../Nematic/EndpointBPair3x15.lean) · [EndpointBPair4x15](../Nematic/EndpointBPair4x15.lean) · [EndpointBPair5x15](../Nematic/EndpointBPair5x15.lean)
  * [EndpointBPair6x15](../Nematic/EndpointBPair6x15.lean) · [EndpointBPair7x15](../Nematic/EndpointBPair7x15.lean) · [EndpointBPair8x15](../Nematic/EndpointBPair8x15.lean) · [EndpointBPair9x15](../Nematic/EndpointBPair9x15.lean) · [EndpointBPair10x15](../Nematic/EndpointBPair10x15.lean) · [EndpointBPair11x15](../Nematic/EndpointBPair11x15.lean)
  * [EndpointBPair12x15](../Nematic/EndpointBPair12x15.lean) · [EndpointBPair13x15](../Nematic/EndpointBPair13x15.lean) · [EndpointBPair14x15](../Nematic/EndpointBPair14x15.lean) · [EndpointBPair15x15](../Nematic/EndpointBPair15x15.lean) · [EndpointBPair0x16](../Nematic/EndpointBPair0x16.lean) · [EndpointBPair1x16](../Nematic/EndpointBPair1x16.lean)
  * [EndpointBPair2x16](../Nematic/EndpointBPair2x16.lean) · [EndpointBPair3x16](../Nematic/EndpointBPair3x16.lean) · [EndpointBPair4x16](../Nematic/EndpointBPair4x16.lean) · [EndpointBPair5x16](../Nematic/EndpointBPair5x16.lean) · [EndpointBPair6x16](../Nematic/EndpointBPair6x16.lean) · [EndpointBPair7x16](../Nematic/EndpointBPair7x16.lean)
  * [EndpointBPair8x16](../Nematic/EndpointBPair8x16.lean) · [EndpointBPair9x16](../Nematic/EndpointBPair9x16.lean) · [EndpointBPair10x16](../Nematic/EndpointBPair10x16.lean) · [EndpointBPair11x16](../Nematic/EndpointBPair11x16.lean) · [EndpointBPair12x16](../Nematic/EndpointBPair12x16.lean) · [EndpointBPair13x16](../Nematic/EndpointBPair13x16.lean)
  * [EndpointBPair14x16](../Nematic/EndpointBPair14x16.lean) · [EndpointBPair15x16](../Nematic/EndpointBPair15x16.lean) · [EndpointBPair16x16](../Nematic/EndpointBPair16x16.lean) · [EndpointBPair0x17](../Nematic/EndpointBPair0x17.lean) · [EndpointBPair1x17](../Nematic/EndpointBPair1x17.lean) · [EndpointBPair2x17](../Nematic/EndpointBPair2x17.lean)
  * [EndpointBPair3x17](../Nematic/EndpointBPair3x17.lean) · [EndpointBPair4x17](../Nematic/EndpointBPair4x17.lean) · [EndpointBPair5x17](../Nematic/EndpointBPair5x17.lean) · [EndpointBPair6x17](../Nematic/EndpointBPair6x17.lean) · [EndpointBPair7x17](../Nematic/EndpointBPair7x17.lean) · [EndpointBPair8x17](../Nematic/EndpointBPair8x17.lean)
  * [EndpointBPair9x17](../Nematic/EndpointBPair9x17.lean) · [EndpointBPair10x17](../Nematic/EndpointBPair10x17.lean) · [EndpointBPair11x17](../Nematic/EndpointBPair11x17.lean) · [EndpointBPair12x17](../Nematic/EndpointBPair12x17.lean) · [EndpointBPair13x17](../Nematic/EndpointBPair13x17.lean) · [EndpointBPair14x17](../Nematic/EndpointBPair14x17.lean)
  * [EndpointBPair15x17](../Nematic/EndpointBPair15x17.lean) · [EndpointBPair16x17](../Nematic/EndpointBPair16x17.lean) · [EndpointBPair17x17](../Nematic/EndpointBPair17x17.lean) · [EndpointBPair0x18](../Nematic/EndpointBPair0x18.lean) · [EndpointBPair1x18](../Nematic/EndpointBPair1x18.lean) · [EndpointBPair2x18](../Nematic/EndpointBPair2x18.lean)
  * [EndpointBPair3x18](../Nematic/EndpointBPair3x18.lean) · [EndpointBPair4x18](../Nematic/EndpointBPair4x18.lean) · [EndpointBPair5x18](../Nematic/EndpointBPair5x18.lean) · [EndpointBPair6x18](../Nematic/EndpointBPair6x18.lean) · [EndpointBPair7x18](../Nematic/EndpointBPair7x18.lean) · [EndpointBPair8x18](../Nematic/EndpointBPair8x18.lean)
  * [EndpointBPair9x18](../Nematic/EndpointBPair9x18.lean) · [EndpointBPair10x18](../Nematic/EndpointBPair10x18.lean) · [EndpointBPair11x18](../Nematic/EndpointBPair11x18.lean) · [EndpointBPair12x18](../Nematic/EndpointBPair12x18.lean) · [EndpointBPair13x18](../Nematic/EndpointBPair13x18.lean) · [EndpointBPair14x18](../Nematic/EndpointBPair14x18.lean)
  * [EndpointBPair15x18](../Nematic/EndpointBPair15x18.lean) · [EndpointBPair16x18](../Nematic/EndpointBPair16x18.lean) · [EndpointBPair17x18](../Nematic/EndpointBPair17x18.lean) · [EndpointBPair18x18](../Nematic/EndpointBPair18x18.lean) · [EndpointBPair0x19](../Nematic/EndpointBPair0x19.lean) · [EndpointBPair1x19](../Nematic/EndpointBPair1x19.lean)
  * [EndpointBPair2x19](../Nematic/EndpointBPair2x19.lean) · [EndpointBPair3x19](../Nematic/EndpointBPair3x19.lean) · [EndpointBPair4x19](../Nematic/EndpointBPair4x19.lean) · [EndpointBPair5x19](../Nematic/EndpointBPair5x19.lean) · [EndpointBPair6x19](../Nematic/EndpointBPair6x19.lean) · [EndpointBPair7x19](../Nematic/EndpointBPair7x19.lean)
  * [EndpointBPair8x19](../Nematic/EndpointBPair8x19.lean) · [EndpointBPair9x19](../Nematic/EndpointBPair9x19.lean) · [EndpointBPair10x19](../Nematic/EndpointBPair10x19.lean) · [EndpointBPair11x19](../Nematic/EndpointBPair11x19.lean) · [EndpointBPair12x19](../Nematic/EndpointBPair12x19.lean) · [EndpointBPair13x19](../Nematic/EndpointBPair13x19.lean)
  * [EndpointBPair14x19](../Nematic/EndpointBPair14x19.lean) · [EndpointBPair15x19](../Nematic/EndpointBPair15x19.lean) · [EndpointBPair16x19](../Nematic/EndpointBPair16x19.lean) · [EndpointBPair17x19](../Nematic/EndpointBPair17x19.lean) · [EndpointBPair18x19](../Nematic/EndpointBPair18x19.lean) · [EndpointBPair19x19](../Nematic/EndpointBPair19x19.lean)
  * [EndpointBPair0x20](../Nematic/EndpointBPair0x20.lean) · [EndpointBPair1x20](../Nematic/EndpointBPair1x20.lean) · [EndpointBPair2x20](../Nematic/EndpointBPair2x20.lean) · [EndpointBPair3x20](../Nematic/EndpointBPair3x20.lean) · [EndpointBPair4x20](../Nematic/EndpointBPair4x20.lean) · [EndpointBPair5x20](../Nematic/EndpointBPair5x20.lean)
  * [EndpointBPair6x20](../Nematic/EndpointBPair6x20.lean) · [EndpointBPair7x20](../Nematic/EndpointBPair7x20.lean) · [EndpointBPair8x20](../Nematic/EndpointBPair8x20.lean) · [EndpointBPair9x20](../Nematic/EndpointBPair9x20.lean) · [EndpointBPair10x20](../Nematic/EndpointBPair10x20.lean) · [EndpointBPair11x20](../Nematic/EndpointBPair11x20.lean)
  * [EndpointBPair12x20](../Nematic/EndpointBPair12x20.lean) · [EndpointBPair13x20](../Nematic/EndpointBPair13x20.lean) · [EndpointBPair14x20](../Nematic/EndpointBPair14x20.lean) · [EndpointBPair15x20](../Nematic/EndpointBPair15x20.lean) · [EndpointBPair16x20](../Nematic/EndpointBPair16x20.lean) · [EndpointBPair17x20](../Nematic/EndpointBPair17x20.lean)
  * [EndpointBPair18x20](../Nematic/EndpointBPair18x20.lean) · [EndpointBPair19x20](../Nematic/EndpointBPair19x20.lean) · [EndpointBPair20x20](../Nematic/EndpointBPair20x20.lean) · [EndpointBPair0x21](../Nematic/EndpointBPair0x21.lean) · [EndpointBPair1x21](../Nematic/EndpointBPair1x21.lean) · [EndpointBPair2x21](../Nematic/EndpointBPair2x21.lean)
  * [EndpointBPair3x21](../Nematic/EndpointBPair3x21.lean) · [EndpointBPair4x21](../Nematic/EndpointBPair4x21.lean) · [EndpointBPair5x21](../Nematic/EndpointBPair5x21.lean) · [EndpointBPair6x21](../Nematic/EndpointBPair6x21.lean) · [EndpointBPair7x21](../Nematic/EndpointBPair7x21.lean) · [EndpointBPair8x21](../Nematic/EndpointBPair8x21.lean)
  * [EndpointBPair9x21](../Nematic/EndpointBPair9x21.lean) · [EndpointBPair10x21](../Nematic/EndpointBPair10x21.lean) · [EndpointBPair11x21](../Nematic/EndpointBPair11x21.lean) · [EndpointBPair12x21](../Nematic/EndpointBPair12x21.lean) · [EndpointBPair13x21](../Nematic/EndpointBPair13x21.lean) · [EndpointBPair14x21](../Nematic/EndpointBPair14x21.lean)
  * [EndpointBPair15x21](../Nematic/EndpointBPair15x21.lean) · [EndpointBPair16x21](../Nematic/EndpointBPair16x21.lean) · [EndpointBPair17x21](../Nematic/EndpointBPair17x21.lean) · [EndpointBPair18x21](../Nematic/EndpointBPair18x21.lean) · [EndpointBPair19x21](../Nematic/EndpointBPair19x21.lean) · [EndpointBPair20x21](../Nematic/EndpointBPair20x21.lean)
  * [EndpointBPair21x21](../Nematic/EndpointBPair21x21.lean) · [EndpointBPair0x22](../Nematic/EndpointBPair0x22.lean) · [EndpointBPair1x22](../Nematic/EndpointBPair1x22.lean) · [EndpointBPair2x22](../Nematic/EndpointBPair2x22.lean) · [EndpointBPair3x22](../Nematic/EndpointBPair3x22.lean) · [EndpointBPair4x22](../Nematic/EndpointBPair4x22.lean)
  * [EndpointBPair5x22](../Nematic/EndpointBPair5x22.lean) · [EndpointBPair6x22](../Nematic/EndpointBPair6x22.lean) · [EndpointBPair7x22](../Nematic/EndpointBPair7x22.lean) · [EndpointBPair8x22](../Nematic/EndpointBPair8x22.lean) · [EndpointBPair9x22](../Nematic/EndpointBPair9x22.lean) · [EndpointBPair10x22](../Nematic/EndpointBPair10x22.lean)
  * [EndpointBPair11x22](../Nematic/EndpointBPair11x22.lean) · [EndpointBPair12x22](../Nematic/EndpointBPair12x22.lean) · [EndpointBPair13x22](../Nematic/EndpointBPair13x22.lean) · [EndpointBPair14x22](../Nematic/EndpointBPair14x22.lean) · [EndpointBPair15x22](../Nematic/EndpointBPair15x22.lean) · [EndpointBPair16x22](../Nematic/EndpointBPair16x22.lean)
  * [EndpointBPair17x22](../Nematic/EndpointBPair17x22.lean) · [EndpointBPair18x22](../Nematic/EndpointBPair18x22.lean) · [EndpointBPair19x22](../Nematic/EndpointBPair19x22.lean) · [EndpointBPair20x22](../Nematic/EndpointBPair20x22.lean) · [EndpointBPair21x22](../Nematic/EndpointBPair21x22.lean) · [EndpointBPair22x22](../Nematic/EndpointBPair22x22.lean)
  * [EndpointBPair0x23](../Nematic/EndpointBPair0x23.lean) · [EndpointBPair1x23](../Nematic/EndpointBPair1x23.lean) · [EndpointBPair2x23](../Nematic/EndpointBPair2x23.lean) · [EndpointBPair3x23](../Nematic/EndpointBPair3x23.lean) · [EndpointBPair4x23](../Nematic/EndpointBPair4x23.lean) · [EndpointBPair5x23](../Nematic/EndpointBPair5x23.lean)
  * [EndpointBPair6x23](../Nematic/EndpointBPair6x23.lean) · [EndpointBPair7x23](../Nematic/EndpointBPair7x23.lean) · [EndpointBPair8x23](../Nematic/EndpointBPair8x23.lean) · [EndpointBPair9x23](../Nematic/EndpointBPair9x23.lean) · [EndpointBPair10x23](../Nematic/EndpointBPair10x23.lean) · [EndpointBPair11x23](../Nematic/EndpointBPair11x23.lean)
  * [EndpointBPair12x23](../Nematic/EndpointBPair12x23.lean) · [EndpointBPair13x23](../Nematic/EndpointBPair13x23.lean) · [EndpointBPair14x23](../Nematic/EndpointBPair14x23.lean) · [EndpointBPair15x23](../Nematic/EndpointBPair15x23.lean) · [EndpointBPair16x23](../Nematic/EndpointBPair16x23.lean) · [EndpointBPair17x23](../Nematic/EndpointBPair17x23.lean)
  * [EndpointBPair18x23](../Nematic/EndpointBPair18x23.lean) · [EndpointBPair19x23](../Nematic/EndpointBPair19x23.lean) · [EndpointBPair20x23](../Nematic/EndpointBPair20x23.lean) · [EndpointBPair21x23](../Nematic/EndpointBPair21x23.lean) · [EndpointBPair22x23](../Nematic/EndpointBPair22x23.lean) · [EndpointBPair23x23](../Nematic/EndpointBPair23x23.lean)
  * [EndpointBPair0x24](../Nematic/EndpointBPair0x24.lean) · [EndpointBPair1x24](../Nematic/EndpointBPair1x24.lean) · [EndpointBPair2x24](../Nematic/EndpointBPair2x24.lean) · [EndpointBPair3x24](../Nematic/EndpointBPair3x24.lean) · [EndpointBPair4x24](../Nematic/EndpointBPair4x24.lean) · [EndpointBPair5x24](../Nematic/EndpointBPair5x24.lean)
  * [EndpointBPair6x24](../Nematic/EndpointBPair6x24.lean) · [EndpointBPair7x24](../Nematic/EndpointBPair7x24.lean) · [EndpointBPair8x24](../Nematic/EndpointBPair8x24.lean) · [EndpointBPair9x24](../Nematic/EndpointBPair9x24.lean) · [EndpointBPair10x24](../Nematic/EndpointBPair10x24.lean) · [EndpointBPair11x24](../Nematic/EndpointBPair11x24.lean)
  * [EndpointBPair12x24](../Nematic/EndpointBPair12x24.lean) · [EndpointBPair13x24](../Nematic/EndpointBPair13x24.lean) · [EndpointBPair14x24](../Nematic/EndpointBPair14x24.lean) · [EndpointBPair15x24](../Nematic/EndpointBPair15x24.lean) · [EndpointBPair16x24](../Nematic/EndpointBPair16x24.lean) · [EndpointBPair17x24](../Nematic/EndpointBPair17x24.lean)
  * [EndpointBPair18x24](../Nematic/EndpointBPair18x24.lean) · [EndpointBPair19x24](../Nematic/EndpointBPair19x24.lean) · [EndpointBPair20x24](../Nematic/EndpointBPair20x24.lean) · [EndpointBPair21x24](../Nematic/EndpointBPair21x24.lean) · [EndpointBPair22x24](../Nematic/EndpointBPair22x24.lean) · [EndpointBPair23x24](../Nematic/EndpointBPair23x24.lean)
  * [EndpointBPair24x24](../Nematic/EndpointBPair24x24.lean)
* [EndpointBGross](../Nematic/EndpointBGross.lean) — Complete nonnegative Gram form
* [EndpointBWords](../Nematic/EndpointBWords.lean) — Short integer filters
* [EndpointBTail](../Nematic/EndpointBTail.lean) — Mirror and static covariances
* [EndpointBTest](../Nematic/EndpointBTest.lean) — Signed spectral window
* [EndpointBAim](../Nematic/EndpointBAim.lean) — Two stationary corrections and the exact target
* Residuals of the signed diagram sum (48 files)
  * [EndpointBCheck0](../Nematic/EndpointBCheck0.lean) · [EndpointBCheck8](../Nematic/EndpointBCheck8.lean) · [EndpointBCheck16](../Nematic/EndpointBCheck16.lean) · [EndpointBCheck24](../Nematic/EndpointBCheck24.lean) · [EndpointBCheck32](../Nematic/EndpointBCheck32.lean) · [EndpointBCheck40](../Nematic/EndpointBCheck40.lean)
  * [EndpointBCheck48](../Nematic/EndpointBCheck48.lean) · [EndpointBCheck56](../Nematic/EndpointBCheck56.lean) · [EndpointBCheck64](../Nematic/EndpointBCheck64.lean) · [EndpointBCheck72](../Nematic/EndpointBCheck72.lean) · [EndpointBCheck80](../Nematic/EndpointBCheck80.lean) · [EndpointBCheck88](../Nematic/EndpointBCheck88.lean)
  * [EndpointBCheck96](../Nematic/EndpointBCheck96.lean) · [EndpointBCheck104](../Nematic/EndpointBCheck104.lean) · [EndpointBCheck112](../Nematic/EndpointBCheck112.lean) · [EndpointBCheck120](../Nematic/EndpointBCheck120.lean) · [EndpointBCheck128](../Nematic/EndpointBCheck128.lean) · [EndpointBCheck136](../Nematic/EndpointBCheck136.lean)
  * [EndpointBCheck144](../Nematic/EndpointBCheck144.lean) · [EndpointBCheck152](../Nematic/EndpointBCheck152.lean) · [EndpointBCheck160](../Nematic/EndpointBCheck160.lean) · [EndpointBCheck168](../Nematic/EndpointBCheck168.lean) · [EndpointBCheck176](../Nematic/EndpointBCheck176.lean) · [EndpointBCheck184](../Nematic/EndpointBCheck184.lean)
  * [EndpointBCheck192](../Nematic/EndpointBCheck192.lean) · [EndpointBCheck200](../Nematic/EndpointBCheck200.lean) · [EndpointBCheck208](../Nematic/EndpointBCheck208.lean) · [EndpointBCheck216](../Nematic/EndpointBCheck216.lean) · [EndpointBCheck224](../Nematic/EndpointBCheck224.lean) · [EndpointBCheck232](../Nematic/EndpointBCheck232.lean)
  * [EndpointBCheck240](../Nematic/EndpointBCheck240.lean) · [EndpointBCheck248](../Nematic/EndpointBCheck248.lean) · [EndpointBCheck256](../Nematic/EndpointBCheck256.lean) · [EndpointBCheck264](../Nematic/EndpointBCheck264.lean) · [EndpointBCheck272](../Nematic/EndpointBCheck272.lean) · [EndpointBCheck280](../Nematic/EndpointBCheck280.lean)
  * [EndpointBCheck288](../Nematic/EndpointBCheck288.lean) · [EndpointBCheck296](../Nematic/EndpointBCheck296.lean) · [EndpointBCheck304](../Nematic/EndpointBCheck304.lean) · [EndpointBCheck312](../Nematic/EndpointBCheck312.lean) · [EndpointBCheck320](../Nematic/EndpointBCheck320.lean) · [EndpointBCheck328](../Nematic/EndpointBCheck328.lean)
  * [EndpointBCheck336](../Nematic/EndpointBCheck336.lean) · [EndpointBCheck344](../Nematic/EndpointBCheck344.lean) · [EndpointBCheck352](../Nematic/EndpointBCheck352.lean) · [EndpointBCheck360](../Nematic/EndpointBCheck360.lean) · [EndpointBCheck368](../Nematic/EndpointBCheck368.lean) · [EndpointBCheck376](../Nematic/EndpointBCheck376.lean)
* [EndpointBBound](../Nematic/EndpointBBound.lean) — A coupling-dependent inequality with certified coefficients
* [EndpointCAux](../Nematic/EndpointCAux.lean) — Integer notation for the certificate
* Evaluating the same commutators at a second price (13 files)
  * [EndpointCRun0](../Nematic/EndpointCRun0.lean) · [EndpointCRun1](../Nematic/EndpointCRun1.lean) · [EndpointCRun2](../Nematic/EndpointCRun2.lean) · [EndpointCRun3](../Nematic/EndpointCRun3.lean) · [EndpointCRun4](../Nematic/EndpointCRun4.lean) · [EndpointCRun5](../Nematic/EndpointCRun5.lean)
  * [EndpointCRun6](../Nematic/EndpointCRun6.lean) · [EndpointCRun7](../Nematic/EndpointCRun7.lean) · [EndpointCRun8](../Nematic/EndpointCRun8.lean) · [EndpointCRun9](../Nematic/EndpointCRun9.lean) · [EndpointCRun10](../Nematic/EndpointCRun10.lean) · [EndpointCRun11](../Nematic/EndpointCRun11.lean)
  * [EndpointCRun12](../Nematic/EndpointCRun12.lean)
* [EndpointCDrift](../Nematic/EndpointCDrift.lean) — A price for the drift
* [EndpointCDims](../Nematic/EndpointCDims.lean) — Multiplicities of the square representations
* Orbit representatives and factors (17 files)
  * [EndpointCPart0](../Nematic/EndpointCPart0.lean) · [EndpointCPart1](../Nematic/EndpointCPart1.lean) · [EndpointCPart2](../Nematic/EndpointCPart2.lean) · [EndpointCPart3](../Nematic/EndpointCPart3.lean) · [EndpointCPart4](../Nematic/EndpointCPart4.lean) · [EndpointCPart5](../Nematic/EndpointCPart5.lean)
  * [EndpointCPart6](../Nematic/EndpointCPart6.lean) · [EndpointCPart7](../Nematic/EndpointCPart7.lean) · [EndpointCPart8](../Nematic/EndpointCPart8.lean) · [EndpointCPart9](../Nematic/EndpointCPart9.lean) · [EndpointCPart10](../Nematic/EndpointCPart10.lean) · [EndpointCPart11](../Nematic/EndpointCPart11.lean)
  * [EndpointCPart12](../Nematic/EndpointCPart12.lean) · [EndpointCPart13](../Nematic/EndpointCPart13.lean) · [EndpointCPart14](../Nematic/EndpointCPart14.lean) · [EndpointCPart15](../Nematic/EndpointCPart15.lean) · [EndpointCPart16](../Nematic/EndpointCPart16.lean)
* Eight relative positions of the orbit representatives (153 files)
  * [EndpointCPair0x0](../Nematic/EndpointCPair0x0.lean) · [EndpointCPair0x1](../Nematic/EndpointCPair0x1.lean) · [EndpointCPair1x1](../Nematic/EndpointCPair1x1.lean) · [EndpointCPair0x2](../Nematic/EndpointCPair0x2.lean) · [EndpointCPair1x2](../Nematic/EndpointCPair1x2.lean) · [EndpointCPair2x2](../Nematic/EndpointCPair2x2.lean)
  * [EndpointCPair0x3](../Nematic/EndpointCPair0x3.lean) · [EndpointCPair1x3](../Nematic/EndpointCPair1x3.lean) · [EndpointCPair2x3](../Nematic/EndpointCPair2x3.lean) · [EndpointCPair3x3](../Nematic/EndpointCPair3x3.lean) · [EndpointCPair0x4](../Nematic/EndpointCPair0x4.lean) · [EndpointCPair1x4](../Nematic/EndpointCPair1x4.lean)
  * [EndpointCPair2x4](../Nematic/EndpointCPair2x4.lean) · [EndpointCPair3x4](../Nematic/EndpointCPair3x4.lean) · [EndpointCPair4x4](../Nematic/EndpointCPair4x4.lean) · [EndpointCPair0x5](../Nematic/EndpointCPair0x5.lean) · [EndpointCPair1x5](../Nematic/EndpointCPair1x5.lean) · [EndpointCPair2x5](../Nematic/EndpointCPair2x5.lean)
  * [EndpointCPair3x5](../Nematic/EndpointCPair3x5.lean) · [EndpointCPair4x5](../Nematic/EndpointCPair4x5.lean) · [EndpointCPair5x5](../Nematic/EndpointCPair5x5.lean) · [EndpointCPair0x6](../Nematic/EndpointCPair0x6.lean) · [EndpointCPair1x6](../Nematic/EndpointCPair1x6.lean) · [EndpointCPair2x6](../Nematic/EndpointCPair2x6.lean)
  * [EndpointCPair3x6](../Nematic/EndpointCPair3x6.lean) · [EndpointCPair4x6](../Nematic/EndpointCPair4x6.lean) · [EndpointCPair5x6](../Nematic/EndpointCPair5x6.lean) · [EndpointCPair6x6](../Nematic/EndpointCPair6x6.lean) · [EndpointCPair0x7](../Nematic/EndpointCPair0x7.lean) · [EndpointCPair1x7](../Nematic/EndpointCPair1x7.lean)
  * [EndpointCPair2x7](../Nematic/EndpointCPair2x7.lean) · [EndpointCPair3x7](../Nematic/EndpointCPair3x7.lean) · [EndpointCPair4x7](../Nematic/EndpointCPair4x7.lean) · [EndpointCPair5x7](../Nematic/EndpointCPair5x7.lean) · [EndpointCPair6x7](../Nematic/EndpointCPair6x7.lean) · [EndpointCPair7x7](../Nematic/EndpointCPair7x7.lean)
  * [EndpointCPair0x8](../Nematic/EndpointCPair0x8.lean) · [EndpointCPair1x8](../Nematic/EndpointCPair1x8.lean) · [EndpointCPair2x8](../Nematic/EndpointCPair2x8.lean) · [EndpointCPair3x8](../Nematic/EndpointCPair3x8.lean) · [EndpointCPair4x8](../Nematic/EndpointCPair4x8.lean) · [EndpointCPair5x8](../Nematic/EndpointCPair5x8.lean)
  * [EndpointCPair6x8](../Nematic/EndpointCPair6x8.lean) · [EndpointCPair7x8](../Nematic/EndpointCPair7x8.lean) · [EndpointCPair8x8](../Nematic/EndpointCPair8x8.lean) · [EndpointCPair0x9](../Nematic/EndpointCPair0x9.lean) · [EndpointCPair1x9](../Nematic/EndpointCPair1x9.lean) · [EndpointCPair2x9](../Nematic/EndpointCPair2x9.lean)
  * [EndpointCPair3x9](../Nematic/EndpointCPair3x9.lean) · [EndpointCPair4x9](../Nematic/EndpointCPair4x9.lean) · [EndpointCPair5x9](../Nematic/EndpointCPair5x9.lean) · [EndpointCPair6x9](../Nematic/EndpointCPair6x9.lean) · [EndpointCPair7x9](../Nematic/EndpointCPair7x9.lean) · [EndpointCPair8x9](../Nematic/EndpointCPair8x9.lean)
  * [EndpointCPair9x9](../Nematic/EndpointCPair9x9.lean) · [EndpointCPair0x10](../Nematic/EndpointCPair0x10.lean) · [EndpointCPair1x10](../Nematic/EndpointCPair1x10.lean) · [EndpointCPair2x10](../Nematic/EndpointCPair2x10.lean) · [EndpointCPair3x10](../Nematic/EndpointCPair3x10.lean) · [EndpointCPair4x10](../Nematic/EndpointCPair4x10.lean)
  * [EndpointCPair5x10](../Nematic/EndpointCPair5x10.lean) · [EndpointCPair6x10](../Nematic/EndpointCPair6x10.lean) · [EndpointCPair7x10](../Nematic/EndpointCPair7x10.lean) · [EndpointCPair8x10](../Nematic/EndpointCPair8x10.lean) · [EndpointCPair9x10](../Nematic/EndpointCPair9x10.lean) · [EndpointCPair10x10](../Nematic/EndpointCPair10x10.lean)
  * [EndpointCPair0x11](../Nematic/EndpointCPair0x11.lean) · [EndpointCPair1x11](../Nematic/EndpointCPair1x11.lean) · [EndpointCPair2x11](../Nematic/EndpointCPair2x11.lean) · [EndpointCPair3x11](../Nematic/EndpointCPair3x11.lean) · [EndpointCPair4x11](../Nematic/EndpointCPair4x11.lean) · [EndpointCPair5x11](../Nematic/EndpointCPair5x11.lean)
  * [EndpointCPair6x11](../Nematic/EndpointCPair6x11.lean) · [EndpointCPair7x11](../Nematic/EndpointCPair7x11.lean) · [EndpointCPair8x11](../Nematic/EndpointCPair8x11.lean) · [EndpointCPair9x11](../Nematic/EndpointCPair9x11.lean) · [EndpointCPair10x11](../Nematic/EndpointCPair10x11.lean) · [EndpointCPair11x11](../Nematic/EndpointCPair11x11.lean)
  * [EndpointCPair0x12](../Nematic/EndpointCPair0x12.lean) · [EndpointCPair1x12](../Nematic/EndpointCPair1x12.lean) · [EndpointCPair2x12](../Nematic/EndpointCPair2x12.lean) · [EndpointCPair3x12](../Nematic/EndpointCPair3x12.lean) · [EndpointCPair4x12](../Nematic/EndpointCPair4x12.lean) · [EndpointCPair5x12](../Nematic/EndpointCPair5x12.lean)
  * [EndpointCPair6x12](../Nematic/EndpointCPair6x12.lean) · [EndpointCPair7x12](../Nematic/EndpointCPair7x12.lean) · [EndpointCPair8x12](../Nematic/EndpointCPair8x12.lean) · [EndpointCPair9x12](../Nematic/EndpointCPair9x12.lean) · [EndpointCPair10x12](../Nematic/EndpointCPair10x12.lean) · [EndpointCPair11x12](../Nematic/EndpointCPair11x12.lean)
  * [EndpointCPair12x12](../Nematic/EndpointCPair12x12.lean) · [EndpointCPair0x13](../Nematic/EndpointCPair0x13.lean) · [EndpointCPair1x13](../Nematic/EndpointCPair1x13.lean) · [EndpointCPair2x13](../Nematic/EndpointCPair2x13.lean) · [EndpointCPair3x13](../Nematic/EndpointCPair3x13.lean) · [EndpointCPair4x13](../Nematic/EndpointCPair4x13.lean)
  * [EndpointCPair5x13](../Nematic/EndpointCPair5x13.lean) · [EndpointCPair6x13](../Nematic/EndpointCPair6x13.lean) · [EndpointCPair7x13](../Nematic/EndpointCPair7x13.lean) · [EndpointCPair8x13](../Nematic/EndpointCPair8x13.lean) · [EndpointCPair9x13](../Nematic/EndpointCPair9x13.lean) · [EndpointCPair10x13](../Nematic/EndpointCPair10x13.lean)
  * [EndpointCPair11x13](../Nematic/EndpointCPair11x13.lean) · [EndpointCPair12x13](../Nematic/EndpointCPair12x13.lean) · [EndpointCPair13x13](../Nematic/EndpointCPair13x13.lean) · [EndpointCPair0x14](../Nematic/EndpointCPair0x14.lean) · [EndpointCPair1x14](../Nematic/EndpointCPair1x14.lean) · [EndpointCPair2x14](../Nematic/EndpointCPair2x14.lean)
  * [EndpointCPair3x14](../Nematic/EndpointCPair3x14.lean) · [EndpointCPair4x14](../Nematic/EndpointCPair4x14.lean) · [EndpointCPair5x14](../Nematic/EndpointCPair5x14.lean) · [EndpointCPair6x14](../Nematic/EndpointCPair6x14.lean) · [EndpointCPair7x14](../Nematic/EndpointCPair7x14.lean) · [EndpointCPair8x14](../Nematic/EndpointCPair8x14.lean)
  * [EndpointCPair9x14](../Nematic/EndpointCPair9x14.lean) · [EndpointCPair10x14](../Nematic/EndpointCPair10x14.lean) · [EndpointCPair11x14](../Nematic/EndpointCPair11x14.lean) · [EndpointCPair12x14](../Nematic/EndpointCPair12x14.lean) · [EndpointCPair13x14](../Nematic/EndpointCPair13x14.lean) · [EndpointCPair14x14](../Nematic/EndpointCPair14x14.lean)
  * [EndpointCPair0x15](../Nematic/EndpointCPair0x15.lean) · [EndpointCPair1x15](../Nematic/EndpointCPair1x15.lean) · [EndpointCPair2x15](../Nematic/EndpointCPair2x15.lean) · [EndpointCPair3x15](../Nematic/EndpointCPair3x15.lean) · [EndpointCPair4x15](../Nematic/EndpointCPair4x15.lean) · [EndpointCPair5x15](../Nematic/EndpointCPair5x15.lean)
  * [EndpointCPair6x15](../Nematic/EndpointCPair6x15.lean) · [EndpointCPair7x15](../Nematic/EndpointCPair7x15.lean) · [EndpointCPair8x15](../Nematic/EndpointCPair8x15.lean) · [EndpointCPair9x15](../Nematic/EndpointCPair9x15.lean) · [EndpointCPair10x15](../Nematic/EndpointCPair10x15.lean) · [EndpointCPair11x15](../Nematic/EndpointCPair11x15.lean)
  * [EndpointCPair12x15](../Nematic/EndpointCPair12x15.lean) · [EndpointCPair13x15](../Nematic/EndpointCPair13x15.lean) · [EndpointCPair14x15](../Nematic/EndpointCPair14x15.lean) · [EndpointCPair15x15](../Nematic/EndpointCPair15x15.lean) · [EndpointCPair0x16](../Nematic/EndpointCPair0x16.lean) · [EndpointCPair1x16](../Nematic/EndpointCPair1x16.lean)
  * [EndpointCPair2x16](../Nematic/EndpointCPair2x16.lean) · [EndpointCPair3x16](../Nematic/EndpointCPair3x16.lean) · [EndpointCPair4x16](../Nematic/EndpointCPair4x16.lean) · [EndpointCPair5x16](../Nematic/EndpointCPair5x16.lean) · [EndpointCPair6x16](../Nematic/EndpointCPair6x16.lean) · [EndpointCPair7x16](../Nematic/EndpointCPair7x16.lean)
  * [EndpointCPair8x16](../Nematic/EndpointCPair8x16.lean) · [EndpointCPair9x16](../Nematic/EndpointCPair9x16.lean) · [EndpointCPair10x16](../Nematic/EndpointCPair10x16.lean) · [EndpointCPair11x16](../Nematic/EndpointCPair11x16.lean) · [EndpointCPair12x16](../Nematic/EndpointCPair12x16.lean) · [EndpointCPair13x16](../Nematic/EndpointCPair13x16.lean)
  * [EndpointCPair14x16](../Nematic/EndpointCPair14x16.lean) · [EndpointCPair15x16](../Nematic/EndpointCPair15x16.lean) · [EndpointCPair16x16](../Nematic/EndpointCPair16x16.lean)
* [EndpointCGross](../Nematic/EndpointCGross.lean) — Complete nonnegative Gram form
* [EndpointCWords](../Nematic/EndpointCWords.lean) — Short integer filters
* [EndpointCTail](../Nematic/EndpointCTail.lean) — Mirror and static covariances
* [EndpointCTest](../Nematic/EndpointCTest.lean) — Signed spectral window
* [EndpointCAim](../Nematic/EndpointCAim.lean) — Two stationary corrections and the exact target
* Residuals of the signed diagram sum (24 files)
  * [EndpointCCheck0](../Nematic/EndpointCCheck0.lean) · [EndpointCCheck8](../Nematic/EndpointCCheck8.lean) · [EndpointCCheck16](../Nematic/EndpointCCheck16.lean) · [EndpointCCheck24](../Nematic/EndpointCCheck24.lean) · [EndpointCCheck32](../Nematic/EndpointCCheck32.lean) · [EndpointCCheck40](../Nematic/EndpointCCheck40.lean)
  * [EndpointCCheck48](../Nematic/EndpointCCheck48.lean) · [EndpointCCheck56](../Nematic/EndpointCCheck56.lean) · [EndpointCCheck64](../Nematic/EndpointCCheck64.lean) · [EndpointCCheck72](../Nematic/EndpointCCheck72.lean) · [EndpointCCheck80](../Nematic/EndpointCCheck80.lean) · [EndpointCCheck88](../Nematic/EndpointCCheck88.lean)
  * [EndpointCCheck96](../Nematic/EndpointCCheck96.lean) · [EndpointCCheck104](../Nematic/EndpointCCheck104.lean) · [EndpointCCheck112](../Nematic/EndpointCCheck112.lean) · [EndpointCCheck120](../Nematic/EndpointCCheck120.lean) · [EndpointCCheck128](../Nematic/EndpointCCheck128.lean) · [EndpointCCheck136](../Nematic/EndpointCCheck136.lean)
  * [EndpointCCheck144](../Nematic/EndpointCCheck144.lean) · [EndpointCCheck152](../Nematic/EndpointCCheck152.lean) · [EndpointCCheck160](../Nematic/EndpointCCheck160.lean) · [EndpointCCheck168](../Nematic/EndpointCCheck168.lean) · [EndpointCCheck176](../Nematic/EndpointCCheck176.lean) · [EndpointCCheck184](../Nematic/EndpointCCheck184.lean)
* [EndpointCBound](../Nematic/EndpointCBound.lean) — A coupling-dependent inequality with certified coefficients
* [Quarter](../Nematic/Quarter.lean) — An independent endpoint estimate from the right-hand certificate
* [CrossingData](../Nematic/CrossingData.lean) — Certified strip tensor, Crossing — Data
* [CrossingChecks](../Nematic/CrossingChecks.lean) — Certified strip tensor, Crossing — Checks
* [CrossingBody](../Nematic/CrossingBody.lean) — Certified strip tensor, Crossing — Body
* [CrossingArm0](../Nematic/CrossingArm0.lean) — Certified strip tensor, Crossing — Arm0
* [CrossingArm1](../Nematic/CrossingArm1.lean) — Certified strip tensor, Crossing — Arm1
* [CrossingRow0](../Nematic/CrossingRow0.lean) — Certified strip tensor, Crossing — Row0
* [CrossingRow1](../Nematic/CrossingRow1.lean) — Certified strip tensor, Crossing — Row1
* [CrossingStep0](../Nematic/CrossingStep0.lean) — Certified strip tensor, Crossing — Step0
* [CrossingStep1](../Nematic/CrossingStep1.lean) — Certified strip tensor, Crossing — Step1
* [CrossingStep2](../Nematic/CrossingStep2.lean) — Certified strip tensor, Crossing — Step2
* [CrossingStep3](../Nematic/CrossingStep3.lean) — Certified strip tensor, Crossing — Step3
* [CrossingBound](../Nematic/CrossingBound.lean) — Certified strip tensor, Crossing — Bound
* [MainWindow](../Nematic/MainWindow.lean) — Matching the stationary corrections on the full interval
* [Consequences](../Nematic/Consequences.lean) — Order, transport, and loop bounds on one interval
