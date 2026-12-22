module

public import XXZ.KickFlat

/-!
# Products of periods add the quadratic observables tested by surviving vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type} {F : Filter ι} {l : Road F p}
  {α β γ : Vecs l} {P Q R S M₁ M₂ : Ops l} {m j : Pts l} {r₁ : ι → ℝ}
variable {d : Clock l} {n₁ n₂ : ℕ} {G H₁ H₂ : ∀ i, Wave (Site (l.L i)) → ℝ}

abbrev ProbeValue (l : Road F p) := ∀ i, Wave (Site (l.L i)) → ℝ

def Bound (l : Road F p) (P : Ops l) := ∃ a : ℝ, ∀ᶠ i in F, ‖P i‖ ≤ a

def main (d : Clock l) (n : ℕ) (P : Ops l) : Ops l :=
  fun i => d.stop n i + (d.s i ^ 2) • P i

def link (d : Clock l) (n k : ℕ) (P Q : Ops l) : Ops l :=
  fun i => d.stop n i * Q i + P i * d.stop k i + (d.s i^2) • (P i*Q i)

structure Jet (d : Clock l) (n : ℕ) (P : Ops l) (G : ProbeValue l) : Prop where
  size : Bound l P
  trace : ∀ α, Flat d α →
    Tendsto (fun i => Pulse.val (α i) (P i) - G i (α i)) F (𝓝 0)

def Code (d : Clock l) (G : ProbeValue l) :=
  ∃ (n : ℕ) (P : Ops l), 0 < n ∧ Jet d n P G ∧ ∀ᶠ i in F, Stable (main d n P i)

theorem main_mul (d : Clock l) (n k) (P Q : Ops l) (i) :
    main d n P i * main d k Q i = main d (n+k) (link d n k P Q) i := by
  simp only [main,link,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,d.plus,smul_add]
  abel

theorem Bound.pos (h : Bound l P) : ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ i in F, ‖P i‖ ≤ a := by
  obtain ⟨a,ha⟩ := h
  exact ⟨|a|,abs_nonneg _,ha.mono fun _ hi => hi.trans (le_abs_self _)⟩

theorem Bound.map (h : Bound l P) (hu : Faint.Small l α) : Faint.Small l (fun i => P i *ᵥ α i) := by
  obtain ⟨a,ha⟩ := h
  exact hu.map (A₁:=P) ha

theorem Bound.mul (h : Bound l P) (g : Bound l Q) : Bound l (fun i => P i * Q i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a*b,(ha.and hb).mono fun _ hi => prod hi.1 hi.2⟩

theorem Bound.add (h : Bound l P) (g : Bound l Q) : Bound l (fun i => P i + Q i) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  exact ⟨a+b,(ha.and hb).mono fun _ hi => (norm_add_le ..).trans (add_le_add hi.1 hi.2)⟩

theorem Bound.scale (h : Bound l P) (d : Clock l) : Bound l (fun i => (d.s i^2) • P i) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  filter_upwards [ha,d.small2] with i hi hj
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans hi

theorem stop_bound (d : Clock l) (n) : Bound l (d.stop n) :=
  ⟨1,Eventually.of_forall (d.norm n)⟩

theorem Bound.zero (h : Bound l P) (hu : ∀ᶠ i in F, mass (α i) = 1)
    (hr : Tendsto r₁ F (𝓝 0)) :
    Tendsto (fun i => r₁ i * Pulse.val (α i) (P i)) F (𝓝 0) := by
  obtain ⟨a,ha⟩ := h
  have ht := hr.norm.mul_const a
  rw [norm_zero,zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hu,ha] with i hi hj
  rw [norm_mul,Real.norm_eq_abs (Pulse.val ..)]
  exact mul_le_mul_of_nonneg_left ((val_abs ..).trans (by rw [hi,mul_one]; exact hj)) (norm_nonneg _)

end XY.Square.Kick
