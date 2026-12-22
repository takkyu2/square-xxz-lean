module

public import XXZ.RaftStep

/-!
# Widths for the lower part of the multiscale argument
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Wake

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {i j h₀ : ℕ}

def factor (i : ℕ) : ℕ := 2^(16+i)
def span (i : ℕ) := 2*(16+i)
def depth (l : ℕ) : ℕ → ℕ
  | 0 => l
  | i+1 => span i + depth l i

def radius (l i : ℕ) : ℕ := 2^(depth l i)

theorem depth_pos (hl : 32 ≤ l) (i : ℕ) : span i ≤ depth l i := by
  induction i with
  | zero => exact hl
  | succ i ih => rw [depth]; unfold span at *; omega

theorem depth_step (hl : 32 ≤ l) (i : ℕ) : depth l (i+1) ≤ 2*depth l i := by
  rw [depth]; have := depth_pos hl i; omega

theorem depth_mono (l : ℕ) : StrictMono (depth l) :=
  strictMono_nat_of_lt_succ fun i => by rw [depth]; unfold span; omega

theorem radius_next (l i : ℕ) :
    radius l (i+1) = Dawn.scale (radius l i) (span i) := by
  rw [radius,radius,depth,pow_add,Dawn.scale]

theorem powers (i : ℕ) : 2^(span i) = (factor i)^2 := by
  rw [span,factor,mul_comm,pow_mul]

theorem span_le (i : ℕ) : span i ≤ factor i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have he : factor (i+1) = 2*factor i := by rw [factor,factor,← add_assoc,pow_succ']
    rw [he]
    unfold span at *
    omega

end XY.Square.Wake
