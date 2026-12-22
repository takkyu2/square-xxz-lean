module

public import XXZ.KickSandwich

/-!
# Two powers of a free time scale, with no reference to the box size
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

structure Clock (l : Road F p) where
  s : ι → ℝ
  pos : ∀ i, 0 < s i
  zero : Tendsto s F (𝓝 0)

namespace Clock

variable (d : Clock l)

def span (i : ι) := (d.s i ^ 4)⁻¹

def stop (n : ℕ) (i : ι) := cold (l.z i) (l.L i) (n*d.span i)

def fast (i : ι) := cold (l.z i) (l.L i) (d.s i)⁻¹

theorem long : Tendsto d.span F atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using d.zero.pow 4,
    Eventually.of_forall fun i => pow_pos (d.pos i) _⟩)

theorem span_pos (i) : 0 < d.span i := inv_pos.mpr (pow_pos (d.pos i) _)

theorem small : ∀ᶠ i in F, d.s i ≤ 1 := d.zero.eventually (ge_mem_nhds zero_lt_one)

theorem sq0 : Tendsto (fun i => d.s i ^ 2) F (𝓝 0) := by simpa using d.zero.pow 2

theorem small2 : ∀ᶠ i in F, d.s i ^ 2 ≤ 1 := d.sq0.eventually (ge_mem_nhds zero_lt_one)

theorem stable (n) : ∀ᶠ i in F, Stable (d.stop n i) := l.zone.mono fun i hi =>
  cold_stable hi _ (mul_nonneg (Nat.cast_nonneg _) (d.span_pos i).le)

theorem norm (n i) : ‖d.stop n i‖ ≤ 1 :=
  cold_norm _ _ (mul_nonneg (Nat.cast_nonneg _) (d.span_pos i).le)

theorem herm (n i) : (d.stop n i).IsHermitian := cold_h ..

theorem plus (n k i) : d.stop n i * d.stop k i = d.stop (n+k) i := by
  rw [stop,stop,stop,cold_add,Nat.cast_add,add_mul]

theorem one (i) : d.stop 1 i = cold (l.z i) (l.L i) (d.span i) := by simp [stop]

theorem pow (n i) : d.stop n i = (d.stop 1 i)^n := by rw [d.one,cold_pow,stop]

theorem fast_stable : ∀ᶠ i in F, Stable (d.fast i) := l.zone.mono fun i hi =>
  cold_stable hi _ (inv_nonneg.mpr (d.pos i).le)

theorem fast_norm (i) : ‖d.fast i‖ ≤ 1 := cold_norm _ _ (inv_nonneg.mpr (d.pos i).le)

theorem short (i) :
    ‖d.stop 1 i*d.fast i-d.stop 1 i‖ ≤ d.s i ^ 3 ∧
    ‖d.fast i*d.stop 1 i-d.stop 1 i‖ ≤ d.s i ^ 3 := by
  rw [d.one]
  have hi := d.pos i
  have hh : (d.s i)⁻¹ / d.span i = d.s i ^ 3 := by unfold span; field_simp
  rw [← hh]
  exact ⟨cold_idle _ _ (by positivity) (d.span_pos i), idle_cold _ _ (by positivity) (d.span_pos i)⟩

end Clock

end XY.Square.Kick
