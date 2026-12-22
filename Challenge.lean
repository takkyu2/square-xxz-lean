module

public import Mathlib

/-!
# The interacting square-lattice model

Standalone specification. Only the public theorem declarations have proof slots.
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareXXZ

/-- A site of the infinite square lattice, in lattice units. -/
abbrev Cell := ℤ × ℤ
/-- A periodic coordinate in a box of side L + 3. -/
abbrev Coord (L : ℕ) := ZMod (L + 3)
/-- The two-dimensional square torus, without a parity restriction on its side. -/
abbrev Site (L : ℕ) := Coord L × Coord L
/-- An occupation configuration with `true` for a particle and `false` for a hole. -/
abbrev Config (X : Type) := X → Bool
/-- Complex amplitudes in the hard-core occupation basis. -/
abbrev Wave (X : Type) := Config X → ℂ
/-- A matrix in that basis, with the final configuration as row index. -/
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
/-- A product of site-labelled creation and annihilation operators, in written order. -/
abbrev Word (X : Type) := List (X × Bool)
/-- A table of complex word moments. Physical consistency is imposed by `Local`. -/
abbrev State := Word Cell → ℂ
/-- Fix the same enumeration of bit strings for abstract and concrete site types. -/
instance (priority := high) configFintype (X : Type) [Fintype X] : Fintype (Config X) :=
  Pi.instFintype
/-- The positive x or y lattice step, selected by `false` or `true` respectively. -/
def step (a : Bool) : Cell := if a then (0, 1) else (1, 0)
/-- Reduction of the two lattice coordinates modulo the side of the torus. -/
def project (L : ℕ) (x : Cell) : Site L := (x.1, x.2)
/-- Change the site labels without reordering the operator factors. -/
def relabel {X Y : Type} (f : X → Y) (w : Word X) : Word Y :=
  w.map fun z => (f z.1, z.2)
/-- The on-site matrix |c⟩⟨1−c| tensored with the identity elsewhere. -/
def ladder {X : Type} (x : X) (c : Bool) : Op X :=
  Matrix.of fun σ τ => if σ x = c ∧ τ = Function.update σ x (!c) then 1 else 0
/-- Matrix of the ordered product. The empty word is the identity. -/
def wordOp {X : Type} [Fintype X] (w : Word X) : Op X :=
  (w.map fun z => ladder z.1 z.2).prod
/-- Squared Hilbert space norm, including every particle-number sector. -/
def mass {X : Type} [Fintype X] (ψ : Wave X) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2
/-- The quadratic form ⟨ψ, Aψ⟩, with no normalization factor. -/
def ev {X : Type} [Fintype X] (ψ : Wave X) (A : Op X) : ℂ :=
  ∑ σ, conj (ψ σ) * A.mulVec ψ σ
/-- Moments of all words in a finite vector, a state when its mass is one. -/
def pureMoments {X : Type} [Fintype X] (ψ : Wave X) (w : Word X) : ℂ :=
  ev ψ (wordOp w)
/-- The matrix b†ₓ bᵧ. At coincident sites this is the number operator. -/
def hop {X : Type} [Fintype X] (x y : X) : Op X := ladder x true * ladder y false
/-- The directed term b†ₓ bₓ₊ₑ on a positive coordinate bond. -/
def bond (L : ℕ) (x : Site L) (a : Bool) : Op (Site L) :=
  hop x (x + project L (step a))
/-- Number of lattice sites in a periodic box. -/
def volume (L : ℕ) : ℝ := Fintype.card (Site L)
/-- Read infinite-lattice words in the box by periodic projection of each site. -/
def inBox (L : ℕ) (ψ : Wave (Site L)) (w : Word Cell) : ℂ :=
  pureMoments ψ (relabel (project L) w)
/-- On every finite set, the entire table of word moments belongs to the
closed convex hull of normalized vector states, i.e. it is a density matrix
state on that full matrix algebra. The same table is used on overlaps. -/
def Local (ω : State) : Prop :=
  ∀ (X : Type) [Fintype X] (f : X ↪ Cell),
    (fun w => ω (relabel f w)) ∈ closedConvexHull ℝ
      {m | ∃ ψ : Wave X, mass ψ = 1 ∧ m = pureMoments ψ}
/-- A locally consistent state invariant under every simultaneous lattice translation. -/
def TI (ω : State) : Prop :=
  Local ω ∧ ∀ x : Cell, ∀ w, ω (relabel (x + ·) w) = ω w
/-- Expected number of particles at the origin. -/
def rho (ω : State) : ℝ := (ω [(0,true), (0,false)]).re
/-- The smaller of the particle density and the hole density. -/
def minority (ω : State) : ℝ := min (rho ω) (1 - rho ω)
/-- Complex one-body density matrix ⟨b†ₓ bᵧ⟩, including its diagonal. -/
def corr (ω : State) (x y : Cell) : ℂ := ω [(x,true), (y,false)]
/-- Real part of the nearest-neighbor correlation along x. -/
def G (ω : State) : ℝ := (corr ω 0 (step false)).re
/-- Number of creation factors minus number of annihilation factors. -/
def charge (w : Word Cell) : ℤ := (w.map fun z => if z.2 then (1 : ℤ) else -1).sum
/-- Global U(1) invariance, expressed as the vanishing of every charged moment. -/
def Symmetric (ω : State) : Prop := ∀ w, charge w ≠ 0 → ω w = 0
/-- The complex order parameter ⟨b₀⟩. -/
def amplitude (ω : State) : ℂ := ω [(0,false)]
/-- Moment ⟨B†B⟩ for B the average of the annihilation operators in a nonempty window. -/
def window (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x ∈ F, ∑ y ∈ F, (corr ω x y).re) / (F.card : ℝ) ^ 2
/-- Infimum of nonempty window moments. `bec_bulk` identifies it with the spatial limit. -/
def condensate (ω : State) : ℝ :=
  sInf {q | ∃ F : Finset Cell, F.Nonempty ∧ q = window ω F}
/-- Total current in the chosen direction from a uniform Peierls phase, in units ℏ = 1. -/
def current (t : ℝ) (L : ℕ) (a : Bool) : Op (Site L) :=
  (Complex.I * (t : ℂ)) • (∑ x, (bond L x a - (bond L x a)ᴴ))

/-- Occupation pair on a bond. The two number operators act on distinct sites. -/
def densityBond (L : ℕ) (x : Site L) (a : Bool) : Op (Site L) :=
  let y := x + project L (step a)
  hop x x * hop y y
/-- Nearest-neighbour repulsion operator with the coupling removed. -/
def interaction (L : ℕ) : Op (Site L) := ∑ x, ∑ a, densityBond L x a
/-- Full Fock Hamiltonian. Both sums use just the positive x and y bonds. -/
def hamiltonian (t K μ : ℝ) (L : ℕ) : Op (Site L) :=
  (∑ x, ((- (t : ℂ)) • (∑ a, (bond L x a + (bond L x a)ᴴ)) - (μ : ℂ) • hop x x)) +
    (K : ℂ) • interaction L
/-- Real expectation of the finite Hamiltonian, homogeneous of degree two in the vector. -/
def energy (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  (ev ψ (hamiltonian t K μ L)).re
/-- A normalized vector minimizing the energy on the full complex unit sphere. -/
def Ground (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop :=
  mass ψ = 1 ∧ ∀ φ, mass φ = 1 → energy t K μ L ψ ≤ energy t K μ L φ
/-- Negative minimum energy per site, with the chemical potential included. -/
def boxPressure (t K μ : ℝ) (L : ℕ) : ℝ :=
  sSup {p | ∃ ψ, mass ψ = 1 ∧ p = -energy t K μ L ψ / volume L}
/-- A pointwise limit on all local words along growing boxes and arbitrary ground vectors. -/
def Bulk (t K μ : ℝ) (ω : State) : Prop :=
  ∃ (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n))), Tendsto L atTop atTop ∧
    (∀ n, Ground t K μ (L n) (ψ n)) ∧ Tendsto (fun n => inBox (L n) (ψ n)) atTop (𝓝 ω)
/-- Normalized trace against exp(−βH) on the full periodic Hilbert space. -/
def gibbs (t K μ β : ℝ) (L : ℕ) (w : Word Cell) : ℂ :=
  let R := NormedSpace.exp ((-(β : ℂ)) • hamiltonian t K μ L)
  (R * wordOp (relabel (project L) w)).trace / R.trace
/-- Real occupation product in a table of word moments. -/
def joint {X : Type} (m : Word X → ℂ) (x y : X) : ℝ :=
  (m [(x,true),(x,false),(y,true),(y,false)]).re
/-- Interaction energy per site, divided by K, with its value specified also at K = 0. -/
def pairs (ω : State) : ℝ := ∑ a, joint ω 0 (step a)
/-- Energy per site in a translation-invariant state, including both bond directions. -/
def densityEnergy (t K μ : ℝ) (ω : State) : ℝ :=
  -2 * t * (∑ a, (corr ω 0 (step a)).re) - μ * rho ω + K * pairs ω
/-- A minimum of the energy density over all translation-invariant states. -/
def Minimizes (t K μ : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy t K μ ω ≤ densityEnergy t K μ η
/-- Supremum of minus the energy density over translation-invariant states. -/
def pressure (t K μ : ℝ) : ℝ := sSup {p | ∃ ω, TI ω ∧ p = -densityEnergy t K μ ω}
/-- Midpoint criterion for an extreme point of the convex set of minimizers. -/
def Extremal (t K μ : ℝ) (ω : State) : Prop :=
  Minimizes t K μ ω ∧ ∀ η ξ, Minimizes t K μ η → Minimizes t K μ ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ
/-- Contact term minus the zero-temperature imaginary-frequency
paramagnetic response of the uniform Peierls current, per lattice site. -/
def kubo (t K μ : ℝ) (a : Bool) (ν : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  let H := hamiltonian t K μ L - (energy t K μ L ψ : ℂ) • (1 : Op (Site L))
  let R := H * (H ^ 2 + ((ν : ℂ) ^ 2) • (1 : Op (Site L)))⁻¹
  let J := current t L a
  (2 * t * (ev ψ (∑ x, bond L x a)).re - 2 * (ev (J.mulVec ψ) R).re) / volume L
/-- Volume first, at each strictly positive imaginary frequency. -/
def Optical (t K μ : ℝ) (a : Bool) (D : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ ν, 0 < ν → ∀ ε, 0 < ε →
    ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → |kubo t K μ a ν L ψ - k ν| < ε) ∧
    Tendsto k (𝓝[>] 0) (𝓝 D)
/-- Infimum of all optical limits. Use only with an existence theorem. -/
def drude (t K μ : ℝ) (a : Bool) : ℝ := sInf {D | Optical t K μ a D}
/-- Derivative of the pressure in the chemical potential at fixed hopping. -/
def filling (t K μ : ℝ) : ℝ := deriv (pressure t K) μ
/-- Finite-site order parameter along the real transverse direction. -/
def transverse (ω : State) : ℝ := (ω [(0,false)] + ω [(0,true)]).re
/-- Maximum transverse moment among one-cell translation invariant minimizers. -/
def M (t K μ : ℝ) : ℝ := sSup {m | ∃ ω, Minimizes t K μ ω ∧ m = transverse ω}
/-- The spin exchange, anisotropy and dimensionless field. -/
def J (t : ℝ) : ℝ := 2 * t
def delta (t K : ℝ) : ℝ := K / J t
def u (t K μ : ℝ) : ℝ := (μ - 2 * K) / J t
/-- Exchange, interaction and chemical potential, with the product topology. -/
abbrev Parameters := ℝ × ℝ × ℝ
def magnetization (z : Parameters) := M z.1 z.2.1 z.2.2
def easyPlane : Set Parameters := {z | 0 < z.1 ∧ |z.2.1| < 2 * z.1}
def ordered : Set Parameters := {z | z ∈ easyPlane ∧ 0 < magnetization z}
/-- Saturation interval when K > −2t. -/
def band (t K : ℝ) := Set.Ioo (-4 * t) (4 * K + 4 * t)

/-- Occupation-number support test on a full Fock vector. -/
def NumberSector {X : Type} [Fintype X] (n : ℤ) (ψ : Wave X) : Prop :=
  ∀ σ, ψ σ ≠ 0 → (∑ x, if σ x then (1 : ℤ) else 0) = n
/-- The reference energy is the unrestricted grand-canonical ground energy. -/
def ChargeGap (t K : ℝ) (L : ℕ) (a : ℝ) : Prop :=
  ∀ (n : ℤ) (ψ : Wave (Site L)), NumberSector n ψ → mass ψ = 1 →
    -boxPressure t K (2*K) L * volume L + a * |(n:ℝ) - volume L/2| ≤ energy t K (2*K) L ψ
/-- Half-width of the largest interval centered at the particle–hole field
on which the infinite-volume pressure has slope exactly one half. -/
def width (t K : ℝ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∀ h : ℝ, |h| ≤ a →
    pressure t K (2*K+h) = pressure t K (2*K) + h/2}
/-- Lower end of this interval. -/
def lowerEdge (t K : ℝ) := 2*K - width t K
/-- Logarithmic pressure per lattice site of the complete periodic heat trace. -/
def thermalPressure (t K μ β : ℝ) (L : ℕ) : ℝ :=
  Real.log (NormedSpace.exp ((-(β:ℂ)) • hamiltonian t K μ L)).trace.re / (β * volume L)

/-- Optical weight in units of twice the hopping times the minority filling.
The saturation limits approach the endpoints from inside the density band. -/
def fraction (t K : ℝ) (a : Bool) (μ : ℝ) : ℝ :=
  drude t K μ a / (2 * t * min (filling t K μ) (1 - filling t K μ))

/-- Sites of the square of side L + 3 with lower left corner (0,0). -/
def square (L : ℕ) : Finset Cell :=
  Finset.univ.map (⟨fun x : Site L => ((x.1.val : ℤ), (x.2.val : ℤ)), by
    intro x y h
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.snd h)))⟩ : Site L ↪ Cell)
/-- Character at momentum (π,π). -/
def stagger (x : Cell) : ℝ := (-1 : ℝ) ^ (x.1 + x.2)
/-- Real staggered two-point function of n − 1/2, in spin-1/2 units. -/
def checkerCorr (ω : State) (x y : Cell) : ℝ :=
  stagger x * stagger y *
    (joint ω x y - ((corr ω x x).re + (corr ω y y).re) / 2 + 1/4)
/-- Expectation of the square of the staggered average over a finite set. -/
def checkerWindow (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x : F, ∑ y : F, checkerCorr ω x y) / (F.card : ℝ)^2
/-- Staggered Bragg weight. Its square-window limit is proved separately. -/
def bz (ω : State) : ℝ :=
  sInf {q | ∃ F : Finset Cell, F.Nonempty ∧ q = checkerWindow ω F}

/-- Every nearest-neighbour occupancy projector has expectation zero.
The local density matrices are supported on independent configurations. -/
def HardSquare (ω : State) : Prop :=
  TI ω ∧ ∀ (x : Cell) (a : Bool), joint ω x (x + step a) = 0
/-- Number of missing particles per site relative to a filled sublattice. -/
def defect (ω : State) := 1/2 - rho ω
/-- Hopping expectation per site, both directions of each undirected edge.
On hard squares this is also the expectation of the compressed hopping. -/
def kinetic (ω : State) := 2 * ∑ a, (corr ω 0 (step a)).re
/-- Variational kinetic gain per missing particle. -/
def Csquare : ℝ :=
  sSup {r | ∃ ω, HardSquare ω ∧ 0 < defect ω ∧ r = kinetic ω / defect ω}
/-- Fixed-field limiting pressure. Independent configurations are used only in this comparison. -/
def hardPressure (t μ : ℝ) : ℝ :=
  sSup {p | ∃ ω, HardSquare ω ∧ p = t * kinetic ω + μ * rho ω}

/-- The auxiliary field is uniform and acts on the full Fock space. -/
def sourceH (t K μ h : ℝ) (L : ℕ) :=
  hamiltonian t K μ L -
    (h:ℂ) • (∑ x : Site L, (ladder x false + (ladder x false)ᴴ))
/-- A simple lowest level and separation from every orthogonal direction if g is positive. -/
def SourceGap (t K μ h g : ℝ) (L : ℕ) : Prop :=
  ∃ (E : ℝ) (ψ : Wave (Site L)), mass ψ = 1 ∧
    sourceH t K μ h L *ᵥ ψ = (E:ℂ) • ψ ∧
    ∀ v, g * (mass v - ‖∑ σ, conj (ψ σ) * v σ‖^2) ≤
      (ev v (sourceH t K μ h L)).re - E * mass v

/-- Ground vector on all particle numbers. The number sectors are coupled when h is positive. -/
def InField (t K μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) :=
  mass ψ = 1 ∧ sourceH t K μ h L *ᵥ ψ = (E:ℂ) • ψ ∧
  ∀ v, E * mass v ≤ (ev v (sourceH t K μ h L)).re
/-- The transverse Pauli matrix perpendicular to the real source. -/
def W {X : Type} (i : X) := Complex.I • (ladder i false - ladder i true)
/-- A two-point function with the ground energy subtracted before exponentiation. -/
def delay (t K μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) (x y : Site L) (s : ℝ) : ℂ :=
  let H := sourceH t K μ h L - (E:ℂ) • (1:Op (Site L))
  ev ψ (W x * NormedSpace.exp ((-(s:ℂ)) • H) * W y)

/-- Global number rotation with annihilation amplitude multiplied by z. -/
def numberRotation (η : State) (z : Circle) : State :=
  fun w => (z : ℂ) ^ (-charge w) * η w
/-- Mixing the full family of local moments by one common Borel probability law. -/
def phaseMixture (η : State) (p : MeasureTheory.ProbabilityMeasure Circle) : State :=
  fun w => ∫ z, numberRotation η z w ∂(p : MeasureTheory.Measure Circle)

/-- Factorization of all local words at large spatial separation. -/
def Clusters (ω : State) : Prop :=
  ∀ u v : Word Cell, Tendsto (fun x : Cell => ω (u ++ relabel (x + ·) v))
    cofinite (𝓝 (ω u * ω v))
/-- Invariance under both translations by the side of the fixed unit cell. -/
def Repeats (L : ℕ) (ω : State) : Prop :=
  Local ω ∧ ∀ (x : Cell) w, ω (relabel (((L+3) • x) + ·) w) = ω w
/-- Equal mixture over the cosets of the period subgroup. -/
def cellMean (L : ℕ) (ω : State) : State :=
  fun w => ∑ i : Site L, (volume L)⁻¹ • ω (relabel (((i.1.val, i.2.val) : Cell) + ·) w)
/-- Energy density evaluated over one period and minimized against all TI competitors. -/
def PeriodicMin (t K μ : ℝ) (L : ℕ) (ω : State) : Prop :=
  Repeats L ω ∧ Minimizes t K μ (cellMean L ω)

/-- The ordinary Euclidean unit sphere, using complex coordinates for the transverse plane. -/
abbrev Direction := {p : ℂ × ℝ // ‖p.1‖^2 + p.2^2 = 1}
/-- Sign reversal of the transverse components on one sublattice. -/
def checkerGauge (ω : State) : State := fun w => (w.map (fun p => (stagger p.1 : ℂ))).prod * ω w
/-- Rotation in the real spin plane with half-angle coordinates (a,b) in the antiferromagnetic gauge. -/
def yRotation (a b : ℝ) (ω : State) : State := fun w =>
  w.foldr (fun p (f : State → ℂ) m =>
    (a:ℂ)^2 * f (fun u => m (p :: u)) - (b:ℂ)^2 * f (fun u => m ((p.1,!p.2) :: u)) +
    (a:ℂ)*b * (f m - 2 * f (fun u => m ((p.1,true) :: (p.1,false) :: u)))) (fun m => m []) ω
/-- The orbit of a state with real transverse polarization. -/
def spinOrbit (η : State) : Set State :=
  {ω | ∃ (a b : ℝ) (z : Circle), a^2+b^2=1 ∧
    ω = numberRotation (checkerGauge (yRotation a b (checkerGauge η))) z}
/-- Connected spatial correlation goes to zero, without averaging over the parity of displacement. -/
def SpatialCluster (ω : State) : Prop :=
  ∀ u v : Word Cell, Tendsto (fun x : Cell => ω (u ++ relabel (x+·) v) -
    ω u * ω (relabel (x+·) v)) cofinite (𝓝 0)
/-- Midpoint extremality within the states allowed by a fixed period. -/
def PeriodicExtreme (t K μ : ℝ) (L : ℕ) (ω : State) : Prop :=
  PeriodicMin t K μ L ω ∧ ∀ η ξ, PeriodicMin t K μ L η → PeriodicMin t K μ L ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ
/-- Barycentre of all word moments against one probability measure on the sphere. -/
def neelMixture (F : Direction → State) (p : MeasureTheory.ProbabilityMeasure Direction) : State :=
  fun w => ∫ d, F d w ∂(p : MeasureTheory.Measure Direction)

abbrev timeIndex := Unit ⊕ Bool ⊕ Bool ⊕ Bool × Bool
abbrev timeWeights := timeIndex → ℂ

def timeShape : timeIndex → Word Cell
  | .inl _ => [(0,true),(0,false)]
  | .inr (.inl b) => [(0,b)]
  | .inr (.inr (.inl k)) => [(0,true),(0,false),(step k,true),(step k,false)]
  | .inr (.inr (.inr (k,false))) => [(0,true),(step k,false)]
  | .inr (.inr (.inr (k,true))) => [(step k,true),(0,false)]

def timeSupport (i : timeIndex) : Finset Cell := ((timeShape i).map Prod.fst).toFinset

def timeField (t K μ h : ℝ) : timeWeights
  | .inl _ => -(μ:ℂ)
  | .inr (.inl _) => -(h:ℂ)
  | .inr (.inr (.inl _)) => K
  | .inr (.inr (.inr _)) => -(t:ℂ)

def timeHit (u : Cell) (i : timeIndex) (a : Cell) := relabel (u-a + ·) (timeShape i)
/-- Commutator against a single ladder operator, evaluated by an arbitrary word functional. -/
def timeSingle (c : timeWeights) (f : State) (z : Cell × Bool) :=
  ∑ i, c i * ∑ a ∈ timeSupport i, (f (timeHit z.1 i a ++ [z]) - f (z :: timeHit z.1 i a))
/-- Leibniz rule on the free word algebra. -/
def timeLayer (c : timeWeights) (f : State) : State := fun w =>
  List.rec (motive := fun _ : Word Cell => State → ℂ) (fun _ => 0)
    (fun z v L m => timeSingle c (fun a => m (a++v)) z + L (fun a => m (z::a))) w f
/-- A bounded solution of the imaginary-time equations on all local words. -/
def Euclidean (t K μ : ℝ) (ω : State) (F : Word Cell → ℝ → State) : Prop :=
  (∀ u v, F u 0 v = ω (u++v)) ∧ ∀ u v s, 0 ≤ s →
    ‖F u s v‖ ≤ 1 ∧ HasDerivWithinAt (fun r => F u r v)
      (-timeLayer (timeField t K μ 0) (F u s) v) (Set.Ici 0) s
/-- Existence of the full two-sided word table and clustering at positive imaginary times. -/
def TimeCluster (t K μ : ℝ) (ω : State) : Prop :=
  ∃ F, Euclidean t K μ ω F ∧ ∀ u v, Tendsto (fun s => F u s v) atTop (𝓝 (ω u * ω v))

/-- First send the unrestricted integer side to infinity at fixed inverse temperature. -/
def heatPressure (t K μ β : ℝ) := limUnder atTop (thermalPressure t K μ β)
/-- Densities of the supporting affine functions at the specified chemical potential. -/
def HeatTangent (t K μ β ρ : ℝ) : Prop :=
  ∀ v : ℝ, heatPressure t K μ β + (v - μ) * ρ ≤ heatPressure t K v β

/-- The zero-average checkerboard character on the four by four cell. -/
def axisMoment (ω : State) : ℝ :=
  (∑ x ∈ square 1, stagger x * (corr ω x x).re) / volume 1

/-- Equal-time two-point function of i(b−b†) at the origin and x. -/
def spatialW (ω : State) (x : Cell) : ℂ :=
  ω [(0,false),(x,true)] + ω [(0,true),(x,false)] -
    ω [(0,false),(x,false)] - ω [(0,true),(x,true)]
/-- On-site imaginary-time correlation of the same Hermitian spin. -/
def temporalW (F : Word Cell → ℝ → State) (s : ℝ) : ℂ :=
  F [(0,false)] s [(0,true)] + F [(0,true)] s [(0,false)] -
    F [(0,false)] s [(0,false)] - F [(0,true)] s [(0,true)]

def logEnvelope (c s : ℝ) : ℝ :=
  Real.exp (-c * (Real.log (Real.exp 1 + s)) ^ ((3:ℝ)/5))

/-- The full Fock minimum and an accumulation point both exist. -/
theorem nonvacuity : ∀ t K μ : ℝ,
    (∀ L, ∃ ψ, Ground t K μ L ψ) ∧ ∃ ω, Bulk t K μ ω := by sorry
/-- All positive integer sides from three onwards, including both parities. -/
theorem thermodynamic : ∀ t K μ : ℝ, Tendsto (boxPressure t K μ) atTop (𝓝 (pressure t K μ)) ∧
    (∃ ω, Minimizes t K μ ω) ∧
    (∀ ω, Minimizes t K μ ω → densityEnergy t K μ ω = -pressure t K μ) := by sorry
/-- No symmetry average of the periodic vector is necessary. -/
theorem periodic : ∀ (t K μ : ℝ), 0 < t → ∀ ω, Bulk t K μ ω → Minimizes t K μ ω := by sorry
/-- Uniform energy error, cooling in each fixed box and symmetric bulk limits. -/
theorem thermal : ∀ t K μ : ℝ,
    (∀ L β, 0 < β → -boxPressure t K μ L ≤ densityEnergy t K μ (gibbs t K μ β L) ∧
      densityEnergy t K μ (gibbs t K μ β L) ≤ -boxPressure t K μ L + 1/β) ∧
    (∀ L, ∃ g, Tendsto (fun β => gibbs t K μ β L) atTop (𝓝 g)) ∧
    (∃ ω, Minimizes t K μ ω ∧ Symmetric ω) ∧
    ∀ (β : ℕ → ℝ) (L : ℕ → ℕ) (ω : State), Tendsto β atTop atTop → Tendsto L atTop atTop →
      Tendsto (fun i => gibbs t K μ (β i) (L i)) atTop (𝓝 ω) → Minimizes t K μ ω ∧ Symmetric ω := by sorry
/-- The heat trace at the symmetry field includes all charge sectors. -/
theorem particle_hole : ∀ t K μ : ℝ, pressure t K (4*K-μ) = pressure t K μ - μ + 2*K ∧
    (∀ L, boxPressure t K (4*K-μ) L = boxPressure t K μ L - μ + 2*K) ∧ ∀ β L, rho (gibbs t K (2*K) β L) = 1/2 := by sorry
/-- All finite and infinite minimizing states in the open density band. -/
theorem interior : ∀ t K μ : ℝ, 0 < t → μ ∈ band t K →
    (∀ L ψ, Ground t K μ L ψ → 0 < minority (inBox L ψ)) ∧ ∀ ω, Minimizes t K μ ω → 0 < minority ω := by sorry
/-- The pressure on the entire ferromagnetic side, including the boundary. -/
theorem strong_attraction : ∀ t K μ : ℝ, 0 < t → K ≤ -2*t → pressure t K μ = max 0 (μ-2*K) := by sorry
/-- Uniqueness, cooling, absence of order and exactly zero optical limit. -/
theorem saturated_region : ∀ t K μ : ℝ, 0 < t → -2*t < K → μ ∉ band t K → M t K μ = 0 ∧ (∃! ω, Minimizes t K μ ω) ∧
    (∀ ω, Minimizes t K μ ω → ((μ ≤ -4*t → rho ω = 0) ∧ (4*K+4*t ≤ μ → rho ω = 1)) ∧ Tendsto (corr ω 0) cofinite (𝓝 0) ∧
      Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω)) ∧ ∀ a D, Optical t K μ a D ↔ D = 0 := by sorry
/-- The maximum is attained by an extreme state, for every coupling triple. -/
theorem maximal_order : ∀ t K μ : ℝ, 0 ≤ M t K μ ∧
    (∀ ω, Minimizes t K μ ω → transverse ω ≤ M t K μ ∧ 2 * ‖amplitude ω‖ ≤ M t K μ) ∧
    (∃ ω, Extremal t K μ ω ∧ transverse ω = M t K μ ∧ condensate ω = M t K μ ^ 2/4) ∧
    ∀ ω, Extremal t K μ ω → condensate ω = ‖amplitude ω‖^2 := by sorry
/-- Joint pressure continuity and the zero set of the maximal magnetization. -/
theorem coupling_limits :
    Continuous (fun p : Parameters => pressure p.1 p.2.1 p.2.2) ∧ UpperSemicontinuous magnetization ∧
    ∀ p, magnetization p = 0 → ContinuousAt magnetization p := by sorry
/-- Exact global phase covariance on all extremal minimizing states. -/
theorem phase_action :
    ∀ t K μ : ℝ, ∀ ω, Extremal t K μ ω → ∀ z : ℂ, ‖z‖ = 1 → Extremal t K μ (fun w => z ^ (-charge w) * ω w) ∧
    amplitude (fun w => z ^ (-charge w) * ω w) = z * amplitude ω := by sorry
/-- The full Peierls resolvent has equal axes and obeys the diamagnetic bound. -/
theorem response_bounds : ∀ t K μ : ℝ, 0 < t →
    (∀ ν : ℝ, 0 < ν → ∀ L ψ, Ground t K μ L ψ → kubo t K μ false ν L ψ = kubo t K μ true ν L ψ ∧
      ∀ a, 0 ≤ kubo t K μ a ν L ψ ∧ kubo t K μ a ν L ψ ≤ 2*t*G (inBox L ψ)) ∧
    (∀ D, Optical t K μ false D ↔ Optical t K μ true D) ∧ ∀ a D E, Optical t K μ a D → Optical t K μ a E → D = E := by sorry
/-- The pure XY slice sweeps all densities, with no selected charge sector. -/
theorem xy_equation : ∀ t : ℝ, 0 < t → ContDiff ℝ 1 (pressure t 0) ∧
    (∀ μ ω, Minimizes t 0 μ ω → HasDerivAt (pressure t 0) (rho ω) μ) ∧
    Continuous (filling t 0) ∧ StrictMonoOn (filling t 0) (Set.Ioo (-4*t) (4*t)) ∧
    Set.BijOn (filling t 0) (Set.Ioo (-4*t) (4*t)) (Set.Ioo 0 1) := by sorry
/-- Every field on the XY slice, with convergence uniform over periodic ground vectors. -/
theorem xy_neutral : ∀ t μ : ℝ, 0 < t → ∀ ω, Minimizes t 0 μ ω → ∀ w, charge w = 0 →
    (∀ η, Minimizes t 0 μ η → ω w = η w) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t 0 μ L ψ → dist (inBox L ψ w) (ω w) < ε := by sorry
/-- Joint cooling and cooling at fixed volume followed by the thermodynamic limit. -/
theorem xy_cooling : ∀ t μ : ℝ, 0 < t → ∃ ω : State, Minimizes t 0 μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t 0 μ η → Symmetric η → η = ω) ∧ Tendsto (fun p : ℝ × ℕ => gibbs t 0 μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t 0 μ β L) atTop (𝓝 (g L))) ∧ Tendsto g atTop (𝓝 ω) := by sorry
/-- Pointwise ODLRO, the exact radius of the circle, and all nonempty windows. -/
theorem xy_order : ∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → 0 < M t 0 μ ∧
    Set.BijOn amplitude {η | Extremal t 0 μ η} (Metric.sphere 0 (M t 0 μ / 2)) ∧ ∀ ω, Minimizes t 0 μ ω →
      Tendsto (corr ω 0) cofinite (𝓝 (((M t 0 μ)^2/4 : ℝ) : ℂ)) ∧ condensate ω = (M t 0 μ)^2 / 4 ∧
      0 < minority ω / 5000 ∧ minority ω / 5000 < condensate ω ∧ ∀ F : Finset Cell, F.Nonempty → condensate ω ≤ window ω F := by sorry
/-- Positive optical weight after the full thermodynamic limit at each positive frequency. -/
theorem xy_optical : ∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → ∀ ω, Minimizes t 0 μ ω →
      (∀ a, corr ω 0 (step a) = (G ω : ℂ)) ∧ drude t 0 μ false = drude t 0 μ true ∧ 0 < G ω ∧ G ω ≤ minority ω ∧
      ∀ a, (∀ D, Optical t 0 μ a D ↔ D = drude t 0 μ a) ∧ 0 < 2 * t * minority ω / 5000 ^ 2 ∧
        2 * t * minority ω / 5000 ^ 2 < 2 * t * condensate ω ^ 2 / G ω ∧
        2 * t * condensate ω ^ 2 / G ω ≤ drude t 0 μ a ∧ drude t 0 μ a ≤ 2 * t * G ω := by sorry
/-- Both XY band edges have a limiting optical fraction of one along each axis. -/
theorem saturation :
    ∀ t : ℝ, 0 < t → Tendsto (filling t 0) (𝓝[>] (-4 * t)) (𝓝 0) ∧ Tendsto (filling t 0) (𝓝[<] (4 * t)) (𝓝 1) ∧
    ∀ a, Tendsto (fraction t 0 a) (𝓝[>] (-4 * t)) (𝓝 1) ∧ Tendsto (fraction t 0 a) (𝓝[<] (4 * t)) (𝓝 1) := by sorry
/-- Odd sides have paired ground sectors and no positive centered charge gap. -/
theorem odd_torus : ∀ (t K : ℝ) (L : ℕ), Odd (L+3) →
    (∃ (n m : ℤ) (ψ φ : Wave (Site L)), n ≠ m ∧
      Ground t K (2*K) L ψ ∧ NumberSector n ψ ∧ Ground t K (2*K) L φ ∧ NumberSector m φ) ∧
    (∀ h : ℝ, boxPressure t K (2*K) L + h/2 + |h| / (2 * volume L) ≤
      boxPressure t K (2*K+h) L) ∧ (∀ a, 0 < a → ¬ ChargeGap t K L a) := by sorry
/-- An exact equivalence in every finite periodic box. -/
theorem charge_test : ∀ (t K : ℝ) (L : ℕ) (a : ℝ), 0 ≤ a → (ChargeGap t K L a ↔ ∀ h : ℝ, |h| ≤ a →
      boxPressure t K (2*K+h) L = boxPressure t K (2*K) L + h/2) := by sorry
/-- Half filling, zero transverse order and the pressure derivative on the plateau interior. -/
theorem plateau_properties : ∀ t K : ℝ, 0 ≤ width t K ∧ width t K ≤ 2 * pressure t K (2*K) ∧
    ∀ h, |h| < width t K → pressure t K (2*K+h) = pressure t K (2*K) + h/2 ∧
      (∀ ω, Minimizes t K (2*K+h) ω → rho ω = 1/2) ∧ M t K (2*K+h) = 0 ∧ HasDerivAt (pressure t K) (1/2) (2*K+h) := by sorry
/-- Each bulk state determines the same response on both axes along all sequences with its neutral limits. -/
theorem bulk_optical_profile :
    ∀ t K μ : ℝ, 0 < t → ∀ ω, Bulk t K μ ω → ∃ (f : ℝ → ℝ) (D : ℝ), MonotoneOn f (Set.Ioi 0) ∧
      (∀ ν, 0 < ν → D ≤ f ν ∧ f ν ≤ 2*t*G ω ∧ ∀ (N : ℕ → ℕ) (φ : ∀ i, Wave (Site (N i))), Tendsto N atTop atTop →
          (∀ i, Ground t K μ (N i) (φ i)) →
          (∀ w, charge w = 0 → Tendsto (fun n => inBox (N n) (φ n) w) atTop (𝓝 (ω w))) →
          ∀ a, Tendsto (fun n => kubo t K μ a ν (N n) (φ n)) atTop (𝓝 (f ν))) ∧
      Tendsto f (𝓝[>] 0) (𝓝 D) ∧ 0 ≤ D ∧ D ≤ 2*t*G ω := by sorry
/-- Both squared spatial averages converge to their exact infima for every translation-invariant state. -/
theorem spatial_averages : ∀ ω : State, TI ω → Tendsto (fun L => window ω (square L)) atTop (𝓝 (condensate ω)) ∧
    Tendsto (fun L => checkerWindow ω (square L)) atTop (𝓝 (bz ω)) ∧ 0 ≤ bz ω ∧ bz ω ≤ 1/4 ∧
    ∀ F : Finset Cell, F.Nonempty → condensate ω ≤ window ω F ∧ bz ω ≤ checkerWindow ω F := by sorry
/-- No mixed minimizing state exceeds the squared radius of a maximally polarized state. -/
theorem maximal_condensation : ∀ t K μ : ℝ, (0 < M t K μ ↔ ∃ ω, Minimizes t K μ ω ∧ 0 < condensate ω) ∧
    ∀ ω, Minimizes t K μ ω → ‖amplitude ω‖^2 ≤ condensate ω ∧ condensate ω ≤ (M t K μ)^2/4 ∧
      (transverse ω = M t K μ → condensate ω = (M t K μ)^2/4) := by sorry
/-- Endpoint inclusion, the optimal cost for deviating from half filling, and zero compressibility. -/
theorem plateau_exact : ∀ t K : ℝ,
    (∀ h, pressure t K (2*K+h) = pressure t K (2*K) + h/2 ↔ |h| ≤ width t K) ∧
    (∀ ω, TI ω → width t K * |rho ω - 1/2| ≤ densityEnergy t K (2*K) ω + pressure t K (2*K)) ∧
    ∀ h, |h| < width t K → HasDerivAt (filling t K) 0 (2*K+h) := by sorry
/-- Hard-square comparison with the complete grand-canonical pressure. -/
theorem hard_square : (∃ ω, HardSquare ω ∧ rho ω = 1/2 ∧ kinetic ω = 0 ∧ bz ω = 1/4) ∧
    (∀ ω, HardSquare ω → 0 ≤ defect ω ∧ kinetic ω ≤ Csquare * defect ω) ∧ 0 ≤ Csquare ∧ Csquare ≤ 8/3 ∧ ∀ t μ : ℝ, 0 < t →
      (∃ ω, HardSquare ω ∧ hardPressure t μ = t * kinetic ω + μ * rho ω) ∧
      (∀ K, hardPressure t μ ≤ pressure t K μ) ∧ Antitone (fun K => pressure t K μ) ∧
      Tendsto (fun K => pressure t K μ) atTop (𝓝 (hardPressure t μ)) ∧ (hardPressure t μ = μ/2 ↔ t * Csquare ≤ μ) := by sorry
/-- The asymptotic lower bound on the physical lower plateau edge, uniform in the hopping unit. -/
theorem edge_lower : (∀ t : ℝ, 0 < t → Tendsto (fun K => pressure t K (2*K) - K) atTop (𝓝 0)) ∧
    (∀ t K : ℝ, pressure t K (lowerEdge t K) = pressure t K (2*K) - K + lowerEdge t K / 2) ∧
    (∀ t K ω, HardSquare ω → t * kinetic ω ≤ lowerEdge t K * defect ω + (pressure t K (2*K) - K)) ∧
    ∀ r : ℝ, r < Csquare → ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → r < lowerEdge t K / t := by sorry
/-- Integer-certified upper bound on the kinetic gain per missing particle. -/
theorem hard_square_upper : (∀ ω, HardSquare ω → kinetic ω ≤ (22786652879901 / 16000000000000) * defect ω) ∧
    Csquare ≤ 22786652879901 / 16000000000000 ∧ Csquare < 1.4241659 := by sorry
/-- The uniform transverse source separates the ground level on the whole closed easy plane. -/
theorem auxiliary_gap : ∀ t K : ℝ, 0 < t → |K| ≤ 2*t → ∀ μ h, 0 < h → ∀ L, SourceGap t K μ h (2*h) L := by sorry
/-- The exclusion-chain trial on the full plane and its implication for the physical edge. -/
theorem hard_square_stripes : (∀ m : ℕ, 0 < m → ∃ ω, HardSquare ω ∧ 0 < defect ω ∧
      (∑ j : Fin m, 2 * Real.cos ((j.val+1:ℝ)*Real.pi/(2*(m:ℝ)+1))) * defect ω ≤ m * kinetic ω) ∧
    4/Real.pi ≤ Csquare ∧ 4/Real.pi < 1.273432 ∧ ∀ r, r < 4/Real.pi → ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → r < lowerEdge t K / t := by sorry
/-- All neutral words have real nonnegative expectation. Every allowed one is strict inside the band. -/
theorem neutral_sign : ∀ t K μ : ℝ, 0 < t → ∀ ω, Minimizes t K μ ω →
    (∀ w : Word Cell, charge w = 0 → ‖ω w‖ = (ω w).re) ∧ (μ ∈ band t K → (∀ x y, 0 < (corr ω x y).re) ∧
      ∀ (X : Type) [Fintype X] (f : X ↪ Cell) (w : Word X),
        charge (relabel f w) = 0 → wordOp w ≠ 0 → 0 < (ω (relabel f w)).re) := by sorry
/-- All finite occupation laws together determine the neutral part of a minimum, at arbitrary K. -/
theorem occupation_determines : ∀ t K μ : ℝ, 0 < t → ∀ ω η, Minimizes t K μ ω → Minimizes t K μ η →
    (∀ (X : Type) [Fintype X] (f : X ↪ Cell) (w : Word X),
      (∀ σ τ : Config X, σ ≠ τ → wordOp w σ τ = 0) → ω (relabel f w) = η (relabel f w)) → ∀ w, charge w = 0 → ω w = η w := by sorry
/-- Nonnegative imaginary-time transverse kernel and its exact integrated row sum at positive source. -/
theorem field_kernel : ∀ t K μ h E : ℝ, 0 < t → |K| ≤ 2*t → 0 < h → ∀ L φ, InField t K μ h E L φ →
    ∀ i, (∀ j s, 0 ≤ s → (delay t K μ h E L φ i j s).im = 0 ∧ 0 ≤ (delay t K μ h E L φ i j s).re) ∧
    Tendsto (fun R : ℝ => ∫ s in (0:ℝ)..R, h * ∑ j, (delay t K μ h E L φ i j s).re) atTop (𝓝 (ev φ (ladder i false)).re) := by sorry
/-- A unique extreme state realizes maximal transverse polarization across the closed plane. -/
theorem polarized : ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t → ∃ ω : State, Extremal t K μ ω ∧ transverse ω = M t K μ ∧
      ∀ η, Minimizes t K μ η → transverse η = M t K μ → ω = η := by sorry
/-- At zero maximum, uniqueness on all words, cooling and isotropic optical response. -/
theorem disordered : ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t → M t K μ = 0 → ∃ ω : State, Minimizes t K μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t K μ η → η = ω) ∧ Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω) ∧
      (∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t K μ β L) atTop (𝓝 (g L))) ∧ Tendsto g atTop (𝓝 ω)) ∧
      ∃ D, (∀ a, Optical t K μ a D) ∧ 0 ≤ D ∧ D ≤ 2*t*G ω := by sorry
/-- Simultaneous transverse and longitudinal Gaussian domination in every even box. -/
theorem gaussian_domination : ∀ t K : ℝ, 0 < t → 0 ≤ K → ∀ L, Even (L+3) →
    ∀ ψ : Wave (Site L), mass ψ = 1 →
      let p := fun x => (ev ψ (ladder x true)).re
      let q := fun x => (ev ψ (hop x x - ((1/2:ℝ):ℂ) • (1 : Op (Site L)))).re;
      -boxPressure t K (2*K) L * volume L +
        (∑ a, ∑ x : Site L, (t * (p x - p (x + project L (step a)))^2 +
          K/2 * (q x + q (x + project L (step a)))^2)) ≤ energy t K (2*K) L ψ := by sorry
/-- A quadratic charge penalty and the inverse-volume gap in even boxes, without a sector restriction on the ground energy. -/
theorem quadratic_charge :
    ∀ t K : ℝ, 0 < t → 0 < K → ∀ L, Even (L+3) → ChargeGap t K L (4*K/volume L) ∧ ∀ ψ : Wave (Site L), mass ψ = 1 →
      -boxPressure t K (2*K) L * volume L + 4*K/volume L * ((∑ x, (ev ψ (hop x x)).re) - volume L/2)^2 ≤ energy t K (2*K) L ψ := by sorry
/-- All repulsive half-filled minimizers have the same density, with global quadratic pressure control. -/
theorem repulsive_center : ∀ t K : ℝ, 0 < t → 0 < K →
    (∀ ω, Minimizes t K (2*K) ω → rho ω = 1/2) ∧ HasDerivAt (pressure t K) (1/2) (2*K) ∧
    ∀ h : ℝ, 0 ≤ pressure t K (2*K+h) - pressure t K (2*K) - h/2 ∧
      pressure t K (2*K+h) - pressure t K (2*K) - h/2 ≤ h^2 / (16*K) := by sorry
/-- Pointwise one-body limit and quantitative square-window error at every repulsive center. -/
theorem center_condensation :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → ∀ ω, Minimizes t K (2*K) ω → Tendsto (corr ω 0) cofinite (𝓝 (condensate ω : ℂ)) ∧
    ∀ L : ℕ, window ω (square L) - condensate ω ≤ 3 * Real.sqrt ((2*t+K)/t) / (2*((L:ℝ)+3)) := by sorry
/-- Pointwise staggered limit and quantitative square-window error for every positive repulsion. -/
theorem center_stagger :
    ∀ t K : ℝ, 0 < t → 0 < K → ∀ ω, Minimizes t K (2*K) ω → Tendsto (checkerCorr ω 0) cofinite (𝓝 (bz ω)) ∧
    ∀ L : ℕ, checkerWindow ω (square L) - bz ω ≤ 3 * Real.sqrt (4*t/K) / (2*((L:ℝ)+3)) := by sorry
/-- Joint continuity of the Bragg weights on the indicated graphs of thermodynamic minimizers. -/
theorem center_continuity : ∀ (t K : ℝ) (ω : State), 0 < t → Minimizes t K (2*K) ω → ∀ (u r : ℕ → ℝ) (v : ℕ → State),
      Tendsto u atTop (𝓝 t) → Tendsto r atTop (𝓝 K) → Tendsto v atTop (𝓝 ω) →
      (∀ i, 0 < u i) → (∀ i, Minimizes (u i) (r i) (2*r i) (v i)) →
      ((∀ i, 0 ≤ r i) → Tendsto (fun i => condensate (v i)) atTop (𝓝 (condensate ω))) ∧
      (0 < K → (∀ i, 0 < r i) → Tendsto (fun i => bz (v i)) atTop (𝓝 (bz ω))) := by sorry
/-- An explicit strong-repulsion lower bound in the spin-1/2 normalization. -/
theorem strong_stagger :
    ∀ t K : ℝ, 0 < t → 0 < K → ∀ ω, Minimizes t K (2*K) ω → 1/4 - 3 * Real.sqrt (4*t/K) / 2 ≤ bz ω ∧
    (144*t < K → 0 < bz ω) ∧ (256*t ≤ K → 1/16 ≤ bz ω) := by sorry
/-- Every repulsive half-filled bulk profile has optical weight at least t times its condensate. -/
theorem center_optical_profile :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → ∀ ω, Bulk t K (2*K) ω → ∃ (f : ℝ → ℝ) (D : ℝ), MonotoneOn f (Set.Ioi 0) ∧
      (∀ ν, 0 < ν → D ≤ f ν ∧ f ν ≤ 2*t*G ω ∧ ∀ (N : ℕ → ℕ) (φ : ∀ i, Wave (Site (N i))), Tendsto N atTop atTop →
          (∀ i, Ground t K (2*K) (N i) (φ i)) →
          (∀ w, charge w = 0 → Tendsto (fun n => inBox (N n) (φ n) w) atTop (𝓝 (ω w))) →
          ∀ a, Tendsto (fun n => kubo t K (2*K) a ν (N n) (φ n)) atTop (𝓝 (f ν))) ∧
      Tendsto f (𝓝[>] 0) (𝓝 D) ∧ t * condensate ω ≤ D ∧ D ≤ 2*t*G ω := by sorry
/-- A repulsive interval of strict condensation and a common positive lower bound at every positive frequency. -/
theorem center_strip : ∃ δ : ℝ, 0 < δ ∧ ∀ t K, 0 < t → 0 ≤ K → K < δ*t → 1/50 < M t K (2*K) ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/10000 < condensate ω) ∧ ∀ ν : ℝ, 0 < ν → ∀ᶠ L in atTop, ∀ ψ, Ground t K (2*K) L ψ →
        ∀ a, t/10000 < kubo t K (2*K) a ν L ψ := by sorry
/-- Real analytic transverse pressure on the closed easy plane and its exact one-sided slope at zero. -/
theorem transverse_pressure : ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t →
    let p := fun h : ℝ => sSup ((fun ω => h*transverse ω + -densityEnergy t K μ ω) '' {ω | TI ω})
    AnalyticOnNhd ℝ p (Set.Ioi 0) ∧
    Tendsto (fun h => (p h - pressure t K μ)/h) (𝓝[>] 0) (𝓝 (M t K μ)) ∧
    ∀ h : ℝ, 0 < h →
      (∃ ω, TI ω ∧ p h = h*transverse ω - densityEnergy t K μ ω) ∧
      ∀ ω, TI ω → p h = h*transverse ω - densityEnergy t K μ ω → HasDerivAt p (transverse ω) h := by sorry
/-- Analytic dependence on a positive ordering source in the presence of any signed three-parameter tangent. -/
theorem tangential_pressure : ∀ t K μ : ℝ, 0 < t → |K| < 2*t → ∀ a b c : ℝ,
    let f := fun h : ℝ => sSup ((fun ω => h*transverse ω + -densityEnergy a b c ω) ''
      {ω | Minimizes t K μ ω})
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    ∀ h : ℝ, 0 < h →
      (∃ ω, Minimizes t K μ ω ∧ f h = h*transverse ω - densityEnergy a b c ω) ∧
      ∀ ω, Minimizes t K μ ω → f h = h*transverse ω - densityEnergy a b c ω →
        HasDerivAt f (transverse ω) h := by sorry
/-- Neutral agreement and uniform limits on every repulsive easy-plane center. -/
theorem center_neutral : ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → ∀ ω, Minimizes t K (2*K) ω → ∀ w, charge w = 0 →
      (∀ η, Minimizes t K (2*K) η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t K (2*K) L ψ → dist (inBox L ψ w) (ω w) < ε := by sorry
/-- Full-trace cooling, both jointly and at fixed volume followed by the thermodynamic limit. -/
theorem center_cooling : ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → ∃ ω : State, Minimizes t K (2*K) ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t K (2*K) η → Symmetric η → η = ω) ∧ Tendsto (fun p : ℝ × ℕ => gibbs t K (2*K) p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t K (2*K) β L) atTop (𝓝 (g L))) ∧ Tendsto g atTop (𝓝 ω) := by sorry
/-- Phase classification, exact ODLRO and relative continuity on the half-filled repulsive easy plane. -/
theorem center_circle : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2 (2*p.2)) {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < 2*p.1} ∧
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → (M t K (2*K) = 0 → ∃! ω, Minimizes t K (2*K) ω) ∧
      (0 < M t K (2*K) → Set.BijOn amplitude {η | Extremal t K (2*K) η} (Metric.sphere 0 (M t K (2*K) / 2))) ∧
      ∀ ω, Minimizes t K (2*K) ω → condensate ω = (M t K (2*K))^2/4 ∧
        Tendsto (corr ω 0) cofinite (𝓝 (((M t K (2*K))^2/4 : ℝ) : ℂ)) := by sorry
/-- Common full optical limit and its condensate lower bound throughout the half-filled repulsive easy plane. -/
theorem center_optical :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → drude t K (2*K) false = drude t K (2*K) true ∧ ∀ ω, Minimizes t K (2*K) ω → ∀ a,
      (∀ D, Optical t K (2*K) a D ↔ D = drude t K (2*K) a) ∧
      t * (M t K (2*K))^2/4 ≤ drude t K (2*K) a ∧ drude t K (2*K) a ≤ 2*t*G ω ∧ (0 < M t K (2*K) → 0 < drude t K (2*K) a) := by sorry
/-- An unconditional repulsive interval with a strictly positive optical weight. -/
theorem center_strip_optical : ∃ δ : ℝ, 0 < δ ∧ ∀ t K, 0 < t → 0 ≤ K → K < δ*t → 1/50 < M t K (2*K) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/10000 < drude t K (2*K) a := by sorry
/-- Size-independent quadratic support against arbitrary mean-zero changes of a uniform real field. -/
theorem field_support : ∀ t K μ h E : ℝ, 0 < t → |K| ≤ 2*t → 0 < h → ∀ L φ, InField t K μ h E L φ →
    ∀ u : Site L → ℝ, ∑ i, u i = 0 → ∀ w : Wave (Site L),
      E * mass w + h * (∑ i, (ev w (ladder i false + ladder i true)).re) +
      h * (∑ i, u i * (ev w (ladder i false + ladder i true)).re) ≤ energy t K μ L w + 8*h*(∑ i, (u i)^2)*mass w := by sorry
/-- Neutral agreement and uniform limits throughout the open easy plane. -/
theorem plane_neutral : ∀ t K μ : ℝ, 0 < t → |K| < 2*t → ∀ ω, Minimizes t K μ ω → ∀ w, charge w = 0 →
      (∀ η, Minimizes t K μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → dist (inBox L ψ w) (ω w) < ε := by sorry
/-- Full-trace cooling, both jointly and at fixed volume followed by the thermodynamic limit. -/
theorem plane_cooling : ∀ t K μ : ℝ, 0 < t → |K| < 2*t → ∃ ω : State, Minimizes t K μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t K μ η → Symmetric η → η = ω) ∧ Tendsto (fun p : ℝ × ℕ => gibbs t K μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t K μ β L) atTop (𝓝 (g L))) ∧ Tendsto g atTop (𝓝 ω) := by sorry
/-- Unique disordered state or full circle of extreme minimizers, with the exact condensate in every state. -/
theorem plane_circle : ∀ t K μ : ℝ, 0 < t → |K| < 2*t → (M t K μ = 0 → ∃! ω, Minimizes t K μ ω) ∧
    (0 < M t K μ → Set.BijOn amplitude {η | Extremal t K μ η} (Metric.sphere 0 (M t K μ / 2))) ∧
    ∀ ω, Minimizes t K μ ω → condensate ω = (M t K μ)^2/4 := by sorry
/-- Existence, uniqueness and isotropy with the unrestricted positive-frequency limit first. -/
theorem plane_optical :
    ∀ t K μ : ℝ, 0 < t → |K| < 2*t → drude t K μ false = drude t K μ true ∧ ∀ ω, Minimizes t K μ ω → ∀ a,
      (∀ D, Optical t K μ a D ↔ D = drude t K μ a) ∧ 0 ≤ drude t K μ a ∧ drude t K μ a ≤ 2*t*G ω := by sorry
/-- Pointwise spatial long-range limit in every easy-plane minimizing state. -/
theorem plane_coherence :
    ∀ t K μ : ℝ, 0 < t → |K| < 2*t → ∀ ω, Minimizes t K μ ω → Tendsto (corr ω 0) cofinite (𝓝 (((M t K μ)^2/4 : ℝ) : ℂ)) := by sorry
/-- Continuity of neutral expectations under any choice of minimizing states. -/
theorem plane_local : ∀ v : Parameters → State, (∀ z, Minimizes z.1 z.2.1 z.2.2 (v z)) →
    ∀ w : Word Cell, charge w = 0 → ContinuousOn (fun z => v z w) easyPlane := by sorry
/-- A continuous filling for the full easy plane, with the whole open range of densities attained. -/
theorem plane_equation :
    ContinuousOn (fun z : Parameters => filling z.1 z.2.1 z.2.2) easyPlane ∧ ∀ t K : ℝ, 0 < t → |K| < 2*t →
      ContDiff ℝ 1 (pressure t K) ∧
      (∀ μ ω, Minimizes t K μ ω → HasDerivAt (pressure t K) (rho ω) μ) ∧ Set.SurjOn (filling t K) (band t K) (Set.Ioo 0 1) := by sorry
/-- The pressure is continuously differentiable in the field through the isotropic boundary. -/
theorem boundary_equation : ∀ t K : ℝ, 0 < t → -2*t < K → K ≤ 2*t → ContDiff ℝ 1 (pressure t K) ∧
    ∀ μ ω, Minimizes t K μ ω → HasDerivAt (pressure t K) (rho ω) μ := by sorry
/-- Continuity of all selected densities at the isotropic boundary, also from the easy-axis side. -/
theorem boundary_filling : ∀ v : Parameters → State, (∀ z, Minimizes z.1 z.2.1 z.2.2 (v z)) →
    ∀ p : Parameters, 0 < p.1 → -2*p.1 < p.2.1 → p.2.1 ≤ 2*p.1 → ContinuousAt (fun z => rho (v z)) p := by sorry
/-- Neutral agreement and uniform limits on the isotropic boundary away from zero longitudinal field. -/
theorem isotropic_neutral : ∀ t μ : ℝ, 0 < t → μ ≠ 4*t → ∀ ω, Minimizes t (2*t) μ ω → ∀ w, charge w = 0 →
      (∀ η, Minimizes t (2*t) μ η → ω w = η w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ ψ, Ground t (2*t) μ L ψ → dist (inBox L ψ w) (ω w) < ε := by sorry
/-- Full-trace cooling, both jointly and at fixed volume followed by the thermodynamic limit. -/
theorem isotropic_cooling : ∀ t μ : ℝ, 0 < t → μ ≠ 4*t → ∃ ω : State, Minimizes t (2*t) μ ω ∧ Symmetric ω ∧
      (∀ η, Minimizes t (2*t) μ η → Symmetric η → η = ω) ∧ Tendsto (fun p : ℝ × ℕ => gibbs t (2*t) μ p.1 p.2) atTop (𝓝 ω) ∧
      ∃ g : ℕ → State, (∀ L, Tendsto (fun β => gibbs t (2*t) μ β L) atTop (𝓝 (g L))) ∧ Tendsto g atTop (𝓝 ω) := by sorry
/-- Unique disordered state or full circle of extreme minimizers, with the exact condensate in every state. -/
theorem isotropic_circle : ∀ t μ : ℝ, 0 < t → μ ≠ 4*t → (M t (2*t) μ = 0 → ∃! ω, Minimizes t (2*t) μ ω) ∧
    (0 < M t (2*t) μ → Set.BijOn amplitude {η | Extremal t (2*t) μ η} (Metric.sphere 0 (M t (2*t) μ / 2))) ∧
    ∀ ω, Minimizes t (2*t) μ ω → condensate ω = (M t (2*t) μ)^2/4 := by sorry
/-- Existence, uniqueness and isotropy with the unrestricted positive-frequency limit first. -/
theorem isotropic_optical :
    ∀ t μ : ℝ, 0 < t → μ ≠ 4*t → drude t (2*t) μ false = drude t (2*t) μ true ∧ ∀ ω, Minimizes t (2*t) μ ω → ∀ a,
      (∀ D, Optical t (2*t) μ a D ↔ D = drude t (2*t) μ a) ∧ 0 ≤ drude t (2*t) μ a ∧ drude t (2*t) μ a ≤ 2*t*G ω := by sorry
/-- Pointwise spatial long-range limit in every minimizing state on the nonzero-field isotropic boundary. -/
theorem isotropic_coherence :
    ∀ t μ : ℝ, 0 < t → μ ≠ 4*t → ∀ ω, Minimizes t (2*t) μ ω → Tendsto (corr ω 0) cofinite (𝓝 (((M t (2*t) μ)^2/4 : ℝ) : ℂ)) := by sorry
/-- Every minimizer is a Borel mixture of one number-rotation orbit, with unique law in the ordered case. -/
theorem phase_law : ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) →
    ∃ η : State, Extremal t K μ η ∧ amplitude η = ((M t K μ / 2 : ℝ) : ℂ) ∧
      (∀ ω, Extremal t K μ ω ↔ ∃ z : Circle, numberRotation η z = ω) ∧
      (∀ ω, Minimizes t K μ ω ↔ ∃ p, phaseMixture η p = ω) ∧ (0 < M t K μ → Function.Injective (phaseMixture η)) := by sorry
/-- Pointwise spatial clustering of the maximally polarized state on the closed plane. -/
theorem maximal_clustering :
    ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t → ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ → Clusters ω := by sorry
/-- No extra periodic minimizers in the easy plane or on its nonzero-field antiferromagnetic boundary. -/
theorem periodic_rigidity :
    ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → ∀ L ω, PeriodicMin t K μ L ω ↔ Minimizes t K μ ω := by sorry
/-- Every periodic minimum is a mixture of a continuous orbit with a common Néel radius and spatial clustering. -/
theorem neel_sphere : ∀ t : ℝ, 0 < t → ∃ (η : State) (F : Direction → State), Minimizes t (2*t) (4*t) η ∧
      transverse η = M t (2*t) (4*t) ∧ Continuous F ∧ Set.range F = spinOrbit η ∧
      (∀ d, SpatialCluster (F d) ∧ ∀ x : Cell, F d [(x,false)] = ((M t (2*t) (4*t)/2 : ℝ) : ℂ) * d.val.1 ∧
        stagger x * ((corr (F d) x x).re - 1/2) = M t (2*t) (4*t)/2 * d.val.2) ∧
      (∀ L, Even (L+3) → ∀ ω, PeriodicExtreme t (2*t) (4*t) L ω ↔ ω ∈ Set.range F) ∧
      (∀ L ω, PeriodicMin t (2*t) (4*t) L ω ↔ Repeats L ω ∧ ∃ p, neelMixture F p = ω) ∧
      (0 < M t (2*t) (4*t) → Function.Injective (neelMixture F)) := by sorry
/-- Uniqueness of all bounded positive-time word correlations with the given initial state. -/
theorem euclidean_unique :
    ∀ t K μ ω P Q, Euclidean t K μ ω P → Euclidean t K μ ω Q → ∀ u s, 0 ≤ s → P u s = Q u s := by sorry
/-- Imaginary-time clustering of every maximal transverse state throughout the closed easy plane. -/
theorem maximal_time_cluster :
    ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t → ∀ η, Minimizes t K μ η → transverse η = M t K μ → TimeCluster t K μ η := by sorry
/-- Imaginary-time clustering for every direction in the Néel orbit. -/
theorem neel_time_cluster : ∀ t : ℝ, 0 < t → ∀ η, Minimizes t (2*t) (4*t) η →
    transverse η = M t (2*t) (4*t) → ∀ ω ∈ spinOrbit η, TimeCluster t (2*t) (4*t) ω := by sorry
/-- Unrestricted integer limit of the grand-canonical log trace with a temperature-independent surface error. -/
theorem thermal_pressure : ∀ t K μ : ℝ, Tendsto (heatPressure t K μ) atTop (𝓝 (pressure t K μ)) ∧
    ∀ β, 0 < β → Tendsto (thermalPressure t K μ β) atTop (𝓝 (heatPressure t K μ β)) ∧
    (∀ L, |thermalPressure t K μ β L - heatPressure t K μ β| ≤ (8*|t|+4*|K|)/(L+3:ℝ)) ∧
    pressure t K μ ≤ heatPressure t K μ β ∧ heatPressure t K μ β ≤ pressure t K μ + 1/β := by sorry
/-- Thermal supporting densities, realization by Gibbs limits and a uniform bound at the repulsive centre. -/
theorem thermal_slopes : ∀ t K β : ℝ, 0 < β → ConvexOn ℝ Set.univ (fun μ => heatPressure t K μ β) ∧
    (∀ μ, ∃ ω : State, TI ω ∧ Symmetric ω ∧ HeatTangent t K μ β (rho ω) ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (gibbs t K μ β ∘ n) atTop (𝓝 ω)) ∧ HeatTangent t K (2*K) β (1/2) ∧
    (0 < t → 0 < K → ∀ ρ, HeatTangent t K (2*K) β ρ → 4*K*(ρ-1/2)^2 ≤ 1/β) := by sorry
/-- A periodic extreme state attains the staggered moment. Its square is common to all minimizing states. -/
theorem axis_magnitude : ∀ t K : ℝ, 0 < t → 2*t < K → ∃ ω, PeriodicExtreme t K (2*K) 1 ω ∧
      (∀ η, PeriodicMin t K (2*K) 1 η → |axisMoment η| ≤ axisMoment ω) ∧ ∀ η, Minimizes t K (2*K) η → bz η = (axisMoment ω)^2 := by sorry
/-- Continuity of the staggered weight on the full open easy-axis half-filling slice. -/
theorem axis_continuity :
    ∀ v : ℝ × ℝ → State, (∀ p, Minimizes p.1 p.2 (2*p.2) (v p)) → ContinuousOn (fun p => bz (v p)) {p | 0 < p.1 ∧ 2*p.1 < p.2} := by sorry
/-- Quadratic pressure lower bound and a square-root bound on width times the order parameter. -/
theorem tilt_bound : ∀ t K : ℝ, 0 < t → 2*t ≤ K → ∀ ω, Minimizes t K (2*K) ω →
    (∀ h, |h| ≤ 2*(2*t+K) → h^2 * max (bz ω) (M t (2*t) (4*t)^2/4) ≤
      4*(2*t+K)*(pressure t K (2*K+h) - pressure t K (2*K) - h/2 + (K-2*t))) ∧
    width t K ^ 2 * max (bz ω) (M t (2*t) (4*t)^2/4) ≤ 4*(K^2-(2*t)^2) := by sorry
/-- A quantitative open-plane interval obtained from the two positive lattice moments. -/
theorem explicit_center : ∀ t K : ℝ, 0 < t → 0 ≤ K → 9*K ≤ 2*t → 1/1000 < (M t K (2*K))^2/4 ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/1000 < condensate ω) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/1000 < drude t K (2*K) a := by sorry
/-- A uniform staggered lower bound throughout the interval of anisotropies starting at 9/5. -/
theorem explicit_axis : ∀ t K : ℝ, 0 < t → 18*t ≤ 5*K → ∀ ω, Minimizes t K (2*K) ω → 1/2000 < bz ω := by sorry
/-- Pointwise power estimates with explicit spatial and imaginary-time thresholds, including the isotropic point. -/
theorem center_power :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K ≤ 2*t → ∀ ω, Minimizes t K (2*K) ω → transverse ω = M t K (2*K) → ∀ L : ℕ,
      (∀ x : Cell, 2*(L+3:ℝ)^3+1 ≤ ‖x‖ → Real.sqrt (L+3:ℝ)*‖spatialW ω x‖ ≤ 16) ∧
      ∀ F, Euclidean t K (2*K) ω F → ∀ s : ℝ, (L+3:ℝ)^3 ≤ s → Real.sqrt (L+3:ℝ)*‖temporalW F s‖ ≤ 5+(1+t)/t := by sorry
/-- Perpendicular-spin correlations in all maximum real transverse magnetization states on the repulsive center. -/
theorem center_decay :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K ≤ 2*t → ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t K (2*K) ω → transverse ω = M t K (2*K) →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/6) ‖x‖) ∧ ∀ F, Euclidean t K (2*K) ω F → ∀ s, 0 ≤ s →
        ‖temporalW F s‖ ≤ C * logEnvelope (1/6) s := by sorry
/-- The transverse and checkerboard intensities exactly partition the squared Néel radius. -/
theorem neel_sum_rule :
    ∀ t : ℝ, 0 < t → ∀ ω, Minimizes t (2*t) (4*t) ω → condensate ω + bz ω = (M t (2*t) (4*t))^2/4 := by sorry
/-- Continuity from the repulsive plane up to the isotropic point and absence of coexisting checkerboard order in its interior. -/
theorem center_endpoint : ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2 (2*p.2)) {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2*p.1} ∧
    ∀ t K : ℝ, 0 < t → 0 < K → K < 2*t → ∀ ω, Minimizes t K (2*K) ω → bz ω = 0 := by sorry
/-- Every easy-axis center has vanishing transverse order, also in the pointwise limit. -/
theorem axis_disjoint : ∀ t K : ℝ, 0 < t → 2*t < K → M t K (2*K) = 0 ∧
    ∀ ω, Minimizes t K (2*K) ω → condensate ω = 0 ∧ Tendsto (corr ω 0) cofinite (𝓝 0) := by sorry
/-- No checkerboard Bragg weight in the easy plane or on the isotropic boundary in a nonzero field. -/
theorem checker_absence :
    ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → ∀ ω, Minimizes t K μ ω → bz ω = 0 := by sorry
/-- The combined intensity is independent of the minimizing state and continuous across the isotropic point. -/
theorem repulsive_intensity : (∀ t K : ℝ, 0 < t → 0 ≤ K → ∀ ω η, Minimizes t K (2*K) ω → Minimizes t K (2*K) η →
      condensate ω + bz ω = condensate η + bz η) ∧ ∀ v : ℝ × ℝ → State, (∀ p, Minimizes p.1 p.2 (2*p.2) (v p)) →
      ContinuousOn (fun p => condensate (v p) + bz (v p)) {p | 0 < p.1 ∧ 0 ≤ p.2} := by sorry
/-- A linear plateau estimate and a uniform charge gap relative to the full Fock minimum on every even torus. -/
theorem strong_plateau : ∀ t K : ℝ, 0 < t → 128*t ≤ K → 2*K-128*t ≤ width t K ∧
    (∀ L, Even (L+3) → ChargeGap t K L (2*K-128*t)) ∧ lowerEdge t K ≤ 128*t := by sorry
/-- The full heat pressure converges exponentially at the center, first taking all integer side lengths. -/
theorem strong_thermal : ∀ t K β : ℝ, 0 < t → 128*t ≤ K → 0 < β →
    β * (heatPressure t K (2*K) β - pressure t K (2*K)) ≤ 2 * Real.exp (-β * (K/2-32*t)) := by sorry
/-- Exponential concentration of every thermal tangent throughout the interior of the maximal plateau. -/
theorem strong_tangent : ∀ t K h β ρ : ℝ, 0 < t → 128*t ≤ K → |h| < width t K → 0 < β →
    HeatTangent t K (2*K+h) β ρ → β * (width t K - |h|) * |ρ-1/2| ≤
      4 * Real.exp (-(β * ((width t K - |h|)/(2*width t K))) * (K/2-32*t)) := by sorry
/-- Uniform charge cost near the hard-square threshold on every sufficiently large even torus. -/
theorem edge_charge : ∀ q : ℝ, Csquare < q → ∃ N : ℝ, ∃ M : ℕ, ∀ t K, 0 < t → N ≤ K/t →
      0 < 2*K-q*t ∧ 2*K-q*t ≤ width t K ∧ ∀ L ≥ M, Even (L+3) → ChargeGap t K L (2*K-q*t) := by sorry
/-- The lower edge divided by hopping converges uniformly as K/t grows, after the thermodynamic limit. -/
theorem edge_limit : (∀ ε : ℝ, 0 < ε → ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → |lowerEdge t K / t - Csquare| < ε) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun K => lowerEdge t K / t) atTop (𝓝 Csquare) := by sorry
/-- Two finite-depth trial states give lower pressure bounds for all real couplings. -/
theorem rotated_trial : ∀ t K c s : ℝ, 0 ≤ c → c^2+s^2 = 1 →
    K/2 + t*c^6 + (t+K/2)*(s*c^3) ≤ pressure t K (2*K) ∧
    K/2 + K/2*c^6 + 2*t*(s*c^3) ≤ pressure t K (2*K) := by sorry
/-- Twelve-site bound at isotropic coupling, with exact cancellation of longer displacements. -/
theorem cluster_pressure : ∀ t : ℝ, 0 < t → pressure t (2*t) (4*t) ≤ 1943/800*t := by sorry
/-- Condensation and a common optical lower bound up to anisotropy 89/200. -/
theorem cluster_center : ∀ t K : ℝ, 0 < t → 0 ≤ K → 100*K ≤ 89*t → 1/1000 < (M t K (2*K))^2/4 ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/1000 < condensate ω) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/1000 < drude t K (2*K) a := by sorry
/-- Uniform staggered lower bound from anisotropy 6/5 onwards. -/
theorem cluster_axis : ∀ t K : ℝ, 0 < t → 12*t ≤ 5*K → ∀ ω, Minimizes t K (2*K) ω → 3/1000 < bz ω := by sorry
/-- On-site imaginary time controls equal-time correlations in the closed plane, with no gap hypothesis. -/
theorem time_distance : ∀ t K μ : ℝ, 0 < t → |K| ≤ 2*t → ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ →
      (∃ F, Euclidean t K μ ω F) ∧ ∀ F, Euclidean t K μ ω F → ∀ s : ℝ, 1 ≤ s → ∀ x : Cell,
      64*(2*|t|+|K|+|μ|+1)*s^3 + s + 1 ≤ ‖x‖ → ‖spatialW ω x‖ ≤ (361+16*(2*|t|+|K|+|μ|+1))/s + 6*‖temporalW F s‖ := by sorry
/-- Power bounds at every interior density of the XY band. -/
theorem xy_power :
    ∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t 0 μ ω → transverse ω = M t 0 μ → ∀ L : ℕ,
      (∀ x : Cell, (64*(2*|t|+|μ|+1)+2)*(L+3:ℝ)^9 ≤ ‖x‖ → Real.sqrt (L+3:ℝ)*‖spatialW ω x‖ ≤ C) ∧
      ∀ F, Euclidean t 0 μ ω F → ∀ s : ℝ, (L+3:ℝ)^3 ≤ s → Real.sqrt (L+3:ℝ)*‖temporalW F s‖ ≤ C := by sorry
/-- The logarithmic envelope for both transverse correlations at every interior XY density. -/
theorem xy_decay :
    ∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t 0 μ ω → transverse ω = M t 0 μ →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/18) ‖x‖) ∧ ∀ F, Euclidean t 0 μ ω F → ∀ s, 0 ≤ s → ‖temporalW F s‖ ≤ C * logEnvelope (1/18) s := by sorry
/-- A Laplace bound for conditional particle insertion at an arbitrary set of sites, uniform down to arbitrarily small positive source. -/
theorem insertion_moment :
    ∀ t K μ h E : ℝ, 0 < t → |K| ≤ 2*t → 0 < h → ∀ L ψ, InField t K μ h E L ψ → ∀ (T : Finset (Site L)) (s : ℝ), 0 < s →
      ∑ σ, ‖ψ σ‖^2 * Real.exp (-4*s*∑ i ∈ T, ‖(ladder i false *ᵥ ψ) σ‖/‖ψ σ‖) ≤
        Real.exp (4*s^2*(T.card + ∑ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re) - 2*s*∑ i ∈ T, (ev ψ (ladder i false)).re) := by sorry
/-- A uniform tail bound for a nearest-neighbour swap under the source ground law, for arbitrary interaction. -/
theorem exchange_tail : ∀ t K μ h E : ℝ, 0 < t → 0 < h → h ≤ 1 → ∀ L ψ, InField t K μ h E L ψ → ∀ n : ℕ, 0 < n →
      ∀ (x : Site L) (a : Bool) (S : Finset (Config (Site L))), let D := 288*(|t|+|K|+|μ|+1)
      (∀ σ ∈ S, σ x ≠ σ (x + project L (step a)) ∧ 16*D*((n:ℝ)+1)^3*(2*n+1)*‖ψ (σ ∘ Equiv.swap x (x + project L (step a)))‖ ≤ t*‖ψ σ‖) →
      t * ∑ σ ∈ S, ‖ψ σ‖^2 ≤ 4*(2*n+1:ℝ)*D*((n:ℝ)+1)/4^n := by sorry
/-- Lower-tail estimate for simultaneous particle or hole insertion, with no independence assumption. -/
theorem sparse_rate :
    ∀ t K μ h E : ℝ, 0 < t → |K| ≤ 2*t → 0 < h → ∀ L ψ, InField t K μ h E L ψ → ∀ (T : Finset (Site L)) (a : ℝ), 0 < a →
      (∀ i ∈ T, a ≤ (ev ψ (ladder i false)).re) → (∀ i ∈ T, ∑ j ∈ T, (ev ψ (W i * W j)).re ≤ 2) →
      ∀ (b : Bool) (S : Finset (Config (Site L))), (∀ σ ∈ S, ∀ i ∈ T, ‖(ladder i b *ᵥ ψ) σ‖ / ‖ψ σ‖ ≤ a/8) →
      ∑ σ ∈ S, ‖ψ σ‖^2 ≤ Real.exp (-(a^2/24)*T.card) := by sorry
/-- Finite-distance current against an arbitrary normalized probe, with a tunable exceptional probability. -/
theorem transfer_test :
    ∀ t K μ h E : ℝ, 0 < t → 0 < h → h ≤ 1 → ∀ L ψ, InField t K μ h E L ψ → ∀ n : ℕ, 0 < n → ∀ (x : Site L) (u : Cell) (v : Wave (Site L)), mass v ≤ 1 →
      let y := x + project L u
      let D := 288*(|t|+|K|+|μ|+1)
      let R := (4*(1+16*D*((n:ℝ)+1)^3*(2*n+1)/t)^2)^(2*(u.1.natAbs+u.2.natAbs))
      ‖∑ σ, conj (v σ) * ((hop x y - hop y x) *ᵥ ψ) σ‖ ≤ 2*√(R*(2*(ev v (sourceH t K μ h L - (E:ℂ) • (1 : Op (Site L)))).re/t)) +
        2*√(R*(4*(2*n+1:ℝ)*D*((n:ℝ)+1)/4^n/t)) := by sorry
/-- Open region of order, continuity, all logarithmic moments and strictly positive optical weight around the entire XY band and a repulsive strip. -/
theorem order_neighborhood : ∃ U : Set Parameters, IsOpen U ∧ U ⊆ ordered ∧ (∀ z ∈ U, ContinuousAt magnetization z ∧
      (∀ d : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ ω, Minimizes z.1 z.2.1 z.2.2 ω → transverse ω = magnetization z →
        (∀ x, ‖spatialW ω x‖ * Real.log (Real.exp 1 + ‖x‖)^d ≤ B) ∧ ∀ F, Euclidean z.1 z.2.1 z.2.2 ω F →
        ∀ s, 0 ≤ s → ‖temporalW F s‖ * Real.log (Real.exp 1 + s)^d ≤ B) ∧
      ∀ k, Optical z.1 z.2.1 z.2.2 k (drude z.1 z.2.1 z.2.2 k) ∧ 0 < drude z.1 z.2.1 z.2.2 k) ∧
    (∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → (t,0,μ) ∈ U) ∧
    ∀ t K : ℝ, 0 < t → 0 ≤ K → 100*K ≤ 89*t → (t,K,2*K) ∈ U := by sorry
/-- One-site magnetization at arbitrary moving sites, with a penalty on the total energy excess above the full ground space. -/
theorem local_magnetization_bound : ∀ p : Parameters, 0 < p.1 → |p.2.1| ≤ 2*p.1 → ∀ a : ℝ, magnetization p < a →
      ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 → ∀ i : Site L, 2 * ‖ev v (ladder i false)‖ <
        a + (energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L) / s := by sorry
/-- Any fixed number of arbitrary moving sites can be simultaneously polarized with arbitrarily small total energy excess. -/
theorem local_magnetization_attainment :
    ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → ∀ n : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q (t,K,μ) < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ j : Fin n → Site L, ∃ v : Wave (Site L), mass v = 1 ∧
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < ε ∧
        ∀ k, M t K μ - ε < 2 * (ev v (ladder (j k) false)).re := by sorry
/-- All normalized trials with small total energy excess obey the same upper bound in every sufficiently large square window, through the full box. -/
theorem local_window_bound : ∀ p : Parameters, 0 < p.1 → ∀ d : ℝ, magnetization p ^ 2 / 4 < d →
      ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q p < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L R : ℕ, N ≤ R → R ≤ L → ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < s →
        window (inBox L v) (square R) < d := by sorry
/-- Fixed-separation complex magnetization differences vanish uniformly in the full low-energy space, even in moving frames. -/
theorem local_phase_equal : ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → ∀ i j : Cell, ∀ ε : ℝ, 0 < ε →
      ∃ (s : ℝ) (N : ℕ), 0 < s ∧ ∀ q : Parameters, dist q (t,K,μ) < s → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L < s → ∀ x : Site L,
        ‖ev v (ladder (x + project L i) false) - ev v (ladder (x + project L j) false)‖ < ε := by sorry
/-- Uniform control of complex magnetization differences at all separations up to arbitrary powers of the inverse total energy excess, taking volume first. -/
theorem polynomial_phase_rigidity : ∀ p : Parameters, 0 < p.1 → (|p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)) →
    ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ n : ℕ, s^(m+1)*(n+1:ℝ) < δ →
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
    ∀ L ≥ N, ∀ u : Wave (Site L), mass u = 1 →
      energy q.1 q.2.1 q.2.2 L u + boxPressure q.1 q.2.1 q.2.2 L * volume L ≤ s →
      ∀ x : Site L, ∀ v : Cell, max v.1.natAbs v.2.natAbs ≤ n →
      ‖ev u (ladder x false) - ev u (ladder (x + project L v) false)‖ < ε := by sorry
/-- Every sufficiently large square within any inverse power of the total excess sees the full condensate in all low-energy trials, taking volume first. -/
theorem polynomial_local_order :
    ∀ p : Parameters, 0 < p.1 → (|p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)) → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (δ : ℝ) (R₀ : ℕ), 0 < δ ∧ ∀ s : ℝ, 0 < s → ∀ R ≥ R₀, s^(m+1)*(R+3:ℝ) < δ →
      ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → 0 < q.1 → |q.2.1| ≤ 2*q.1 →
      ∀ L ≥ N, ∀ v : Wave (Site L), mass v = 1 →
        energy q.1 q.2.1 q.2.2 L v + boxPressure q.1 q.2.1 q.2.2 L * volume L ≤ s →
        |window (inBox L v) (square R) - magnetization p^2/4| < ε := by sorry
/-- Directed exchanges survive occupation-dependent deletions with exponentially small failure probability. The auxiliary source is taken to zero at fixed volume. -/
theorem robust_exchange :
    ∀ p : Parameters, 0 < p.1 → (|p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)) → 0 < magnetization p → ∀ m : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∀ᶠ n : ℕ in atTop, ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ψ, InField p.1 p.2.1 p.2.2 h E L ψ →
    ∀ k : ℕ, 0 < k → ∀ F G : Finset (Site L), Disjoint F G → n*(k+4:ℝ)^2 ≤ F.card → n*(k+4:ℝ)^2 ≤ G.card →
    ∀ o : Site L, (∀ x ∈ F ∪ G, ∃ v : Cell, max v.1.natAbs v.2.natAbs ≤ n^(m+1)+2 ∧ o+x = project L v) →
    ∀ U : Finset (Config (Site L)), (∀ σ ∈ U, ∃ S ⊆ F, ∃ T ⊆ G,
      (F.card:ℝ)*G.card - S.card*(T.card:ℝ) ≤ r^2*((F.card:ℝ)*G.card) ∧
      ∀ x ∈ S, ∀ y ∈ T, ‖(hop x y *ᵥ ψ) σ‖ ≤ magnetization p^2/(48*k)*‖ψ σ‖) →
    ∑ σ ∈ U, ‖ψ σ‖^2 ≤ 4*((8*r/magnetization p^2)^k)^2 := by sorry
/-- Low-energy current bound on the whole square of side 2^(n^10), with a stretched logarithmic error uniform under small changes of the couplings at each fixed scale. -/
theorem ordered_current :
    ∀ p : Parameters, 0 < p.1 → (|p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)) → 0 < magnetization p → ∀ᶠ n : ℕ in atTop, ∀ᶠ q in 𝓝 p, 0 < q.1 → |q.2.1| ≤ 2*q.1 →
    ∀ᶠ L in atTop, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ψ, InField q.1 q.2.1 q.2.2 h E L ψ →
    ∀ i j : ℕ × ℕ, max (max i.1 i.2) (max j.1 j.2) < 2^(n^10) → ∀ v : Wave (Site L), mass v ≤ 1 →
    (ev v (sourceH q.1 q.2.1 q.2.2 h L - (E:ℂ) • (1 : Op (Site L)))).re ≤ ((2:ℝ)^(n^10+n^10/2))⁻¹*q.1 →
    let x := project L (i.1,i.2)
    let y := project L (j.1,j.2)
    ‖∑ σ, conj (v σ) * ((hop x y - hop y x) *ᵥ ψ) σ‖ ≤ ((2:ℝ)^(8*n^6))⁻¹ := by sorry
/-- Stretched logarithmic decay in the phase attaining the maximal transverse magnetization in the ordered easy plane and on the ordered nonzero-field isotropic boundary. -/
theorem ordered_decay : ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → 0 < M t K μ →
    ∃ C : ℝ, 0 < C ∧ ∀ ω, Minimizes t K μ ω → transverse ω = M t K μ →
      (∀ x, ‖spatialW ω x‖ ≤ C * logEnvelope (1/100000) ‖x‖) ∧ (∃ F, Euclidean t K μ ω F) ∧
      ∀ F, Euclidean t K μ ω F → ∀ s, 0 ≤ s → ‖temporalW F s‖ ≤ C * logEnvelope (1/100000) s := by sorry
/-- Strictly positive, unique and isotropic optical Drude weight in the ordered easy plane and on the ordered nonzero-field isotropic boundary. -/
theorem ordered_optical : ∀ t K μ : ℝ, 0 < t → (|K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) → 0 < M t K μ →
    drude t K μ false = drude t K μ true ∧ ∀ ω, Minimizes t K μ ω → ∀ k,
      (∀ D, Optical t K μ k D ↔ D = drude t K μ k) ∧
      0 < drude t K μ k ∧ drude t K μ k ≤ 2*t*G ω := by sorry
/-- The maximal transverse magnetization is jointly continuous at every easy-plane point and the ordered set is open in all three parameters. -/
theorem plane_continuity :
    (∀ p ∈ easyPlane, ContinuousAt magnetization p) ∧ ContinuousOn magnetization easyPlane ∧ IsOpen ordered := by sorry
/-- The qubit-star lower bounds for the full centered pressure, with the auxiliary spins eliminated before any limit. -/
theorem star_pressure : ∀ t K r : ℝ, 0 ≤ t → 0 ≤ K → 0 < r → 3*r^2 < 1 →
    K/2 + (2*r*(1-3*r^2)*(K+2*t)+(2*t)*((1-6*r^2)^2+r^2))/(2*(1+r^2)) ≤ pressure t K (2*K) ∧
    K/2 + (2*r*(1-3*r^2)*(2*t+2*t)+K*((1-6*r^2)^2+r^2))/(2*(1+r^2)) ≤ pressure t K (2*K) := by sorry
/-- Joint continuity on the easy plane including the entire antiferromagnetic isotropic face, also at zero field. -/
theorem boundary_continuity :
    ContinuousOn magnetization {p : Parameters | 0 < p.1 ∧ -(2*p.1) < p.2.1 ∧ p.2.1 ≤ 2*p.1} := by sorry
/-- Isotropic pressure from the complete integer spatial Gram certificate. -/
theorem spatial_upper : ∀ t : ℝ, 0 < t → pressure t (2*t) (4*t) ≤
      t*(1+4*(1693912882146735570257053351/4951760157141521099596496896)) := by sorry
/-- Two certified affine lower bounds on the full centered pressure from reflected strips of widths one and two. -/
theorem strip_pressure : ∀ t K : ℝ, 0 ≤ t → 0 ≤ K →
    4*t*(144253215/10^9) + 2*K*(187703159/10^9) ≤ pressure t K (2*K) - K/2 ∧
    4*t*(177774342/10^9) + 2*K*(156614924/10^9) ≤ pressure t K (2*K) - K/2 := by sorry
/-- Quarter-turn comparison of the centered pressures and rotated variational lines. -/
theorem turned_pressure :
    (∀ t K : ℝ, 0 < 2*t+K → pressure ((2*t+K)/4) (2*t) (2*(2*t)) - t ≤ pressure t K (2*K) - K/2) ∧
    ∀ K : ℝ, 0 ≤ K → 2 * max (0.2598297665 + 0.0721266075*K) (0.245502095 + 0.088887171*K) ≤
      pressure (1/2) K (2*K) - K/2 := by sorry
/-- Uniform lower bound for the squared radius of the Néel sphere. -/
theorem neel_lower :
    ∀ t : ℝ, 0 < t → 81/10000 ≤ M t (2*t) (4*t)^2/4 := by sorry
/-- One dimensionless neighbourhood with order, optical stiffness and checkerboard order on the respective sides. -/
theorem isotropic_neighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
    (∀ t K μ, 0 < t → 1-ε < delta t K → delta t K ≤ 1 → |u t K μ| < ε →
      (K ≠ 2*t ∨ μ ≠ 4*t) → 4/25 < M t K μ ∧
      (∀ ω, Minimizes t K μ ω → 1/200 < condensate ω) ∧
      ∀ k, Optical t K μ k (drude t K μ k) ∧ 0 < drude t K μ k) ∧
    ∀ t K, 0 < t → 1 < delta t K → delta t K < 1+ε →
      ∀ ω, Minimizes t K (2*K) ω → 1/200 < bz ω := by sorry
/-- Square root upper bound for the half-width above the isotropic point. -/
theorem width_sqrt :
    ∀ t K : ℝ, 0 < t → 1 < delta t K → delta t K ≤ 2 →
    width t K / J t ≤ 39 * Real.sqrt (delta t K - 1) := by sorry
/-- Explicit half-filling interval on the two sides of isotropy. -/
theorem isotropic_band :
    ∀ t K : ℝ, 0 < t → |delta t K - 1| ≤ 1/4200 →
    ∀ ω, Minimizes t K (2*K) ω → (K < 2*t → 1/1000 ≤ condensate ω) ∧
      (2*t < K → 1/2000 ≤ bz ω) := by sorry
/-- A common positive checkerboard bound on the entire easy-axis half-line. -/
theorem checkerboard_order :
    ∀ t K : ℝ, 0 < t → 2*t < K → ∀ ω, Minimizes t K (2*K) ω → 1/2000 ≤ bz ω := by sorry
/-- The easy-axis limit selects the entire squared Néel radius in the longitudinal direction. -/
theorem axis_endpoint :
    ∀ t : ℝ, 0 < t → ∀ (K : ℕ → ℝ) (w : ℕ → State), Tendsto K atTop (𝓝 (2*t)) →
    (∀ i, 2*t < K i) → (∀ i, Minimizes t (K i) (2*K i) (w i)) →
    Tendsto (fun i => bz (w i)) atTop (𝓝 (M t (2*t) (4*t)^2/4)) := by sorry
/-- Strict nearest-neighbor charge-two expectation in the maximally polarized transverse state. -/
theorem neel_pair :
    ∀ t : ℝ, 0 < t → ∀ ω, Minimizes t (2*t) (4*t) ω → transverse ω = M t (2*t) (4*t) →
    ∀ e, 0 < (ω [(0,false),(step e,false)]).re := by sorry
/-- Uniform condensate and optical weight along the entire repulsive easy-plane center line. -/
theorem repulsive_plane :
    ∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → 1/1000 ≤ (M t K (2*K))^2/4 ∧
    (∀ ω, Minimizes t K (2*K) ω → 1/1000 ≤ condensate ω) ∧
    ∀ k, Optical t K (2*K) k (drude t K (2*K) k) ∧ t/1000 ≤ drude t K (2*K) k := by sorry
/-- One open set covering both signs near the XY band, the repulsive centers and an isotropic corner. -/
theorem ordered_region :
    IsOpen ordered ∧
    (∀ z ∈ ordered, ∀ k, Optical z.1 z.2.1 z.2.2 k (drude z.1 z.2.1 z.2.2 k) ∧ 0 < drude z.1 z.2.1 z.2.2 k) ∧
    (∀ t μ : ℝ, 0 < t → μ ∈ Set.Ioo (-4*t) (4*t) → ∃ r : ℝ, 0 < r ∧ ∀ K : ℝ, |K| < r → (t,K,μ) ∈ ordered) ∧
    (∀ t K : ℝ, 0 < t → 0 ≤ K → K < 2*t → (t,K,2*K) ∈ ordered) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ t K μ, 0 < t → 1-ε < delta t K → delta t K < 1 → |u t K μ| < ε → (t,K,μ) ∈ ordered := by sorry
/-- A positive half-width, charge gap and exponential concentration for every easy-axis coupling. -/
theorem axis_plateau :
    ∀ t K : ℝ, 0 < t → 2*t < K → ∃ (a c C b : ℝ) (R N : ℕ),
      0 < a ∧ a ≤ width t K ∧ 0 < c ∧ 0 < C ∧ 0 < b ∧ 0 < R ∧
      (∀ L ≥ N, 2*R ∣ L+3 → ChargeGap t K L a ∧ ∀ β ≥ b, ∀ h : ℝ, |h| ≤ a →
        thermalPressure t K (2*K+h) β L - thermalPressure t K (2*K) β L - h/2 ∈ Set.Icc 0 (C*Real.exp (-(β*c)))) ∧
      ∀ β ≥ b, ∀ h ρ : ℝ, |h| < a → HeatTangent t K (2*K+h) β ρ → (a-|h|)*|ρ-1/2| ≤ C*Real.exp (-(β*c)) := by sorry
/-- The height-nine trial beats the stripe constant, with the same open bounds for the limiting lower edge. -/
theorem hard_square_strict :
    4/Real.pi < 1.273432 ∧ 1.273432 < Csquare ∧ Csquare < 1.4241659 ∧
    ∃ N : ℝ, ∀ t K, 0 < t → N ≤ K/t → 1.273432 < lowerEdge t K / t ∧ lowerEdge t K / t < 1.4241659 := by sorry
/-- Uniform linear lower and square-root upper bounds on the half-width near the isotropic point. -/
theorem width_linear :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ t K : ℝ, 0 < t → 1 < delta t K → delta t K < 1+ε →
      c*(delta t K-1) ≤ width t K / J t ∧ width t K / J t ≤ 39 * Real.sqrt (delta t K-1) := by sorry
end SquareXXZ
