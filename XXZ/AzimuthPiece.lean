module

public import XXZ.AzimuthUnit

/-!
# Depth bounds for expressions with uniformly bounded intermediate products
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

inductive Piece (S : Op X → Prop) : ℕ → Op X → Prop
  | atom {A : Op X} {n : ℕ} : S A → Piece S n A
  | one (n : ℕ) : Piece S n 1
  | plus {A B : Op X} {n : ℕ} (c : ℂ) : ‖c‖ ≤ 1 → Piece S n A → Piece S n B → Piece S (n+1) (A+c • B)
  | prod {A B : Op X} {n : ℕ} : ‖A‖ ≤ 2 → ‖B‖ ≤ 2 → Piece S n A → Piece S n B → Piece S (n+1) (A*B)

theorem Piece.inc (h : Piece S₀ n A) (he : n ≤ m) : Piece S₀ m A := by
  induction h generalizing m with
  | atom h => exact .atom h
  | one => exact .one _
  | plus c hc _ _ ih₁ ih₂ =>
    obtain _|m := m
    · omega
    exact .plus c hc (ih₁ (by omega)) (ih₂ (by omega))
  | prod ha hb _ _ ih₁ ih₂ =>
    obtain _|m := m
    · omega
    exact .prod ha hb (ih₁ (by omega)) (ih₂ (by omega))

theorem Piece.minus (h : Piece S₀ n A) (g : Piece S₀ n B) : Piece S₀ (n+1) (A-B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact .plus _ (by simp) h g

theorem Piece.star (h : Piece S₀ n A) (hs : ∀ B, S₀ B → S₀ Bᴴ) :
    Piece S₀ n Aᴴ := by
  induction h with
  | atom h => exact .atom (hs _ h)
  | one => rw [conjTranspose_one]; exact .one _
  | plus c hc _ _ ih₁ ih₂ =>
    rw [conjTranspose_add,conjTranspose_smul]
    exact .plus _ (by rwa [norm_star]) ih₁ ih₂
  | prod ha hb _ _ ih₁ ih₂ =>
    rw [conjTranspose_mul]
    exact .prod (adj_le hb) (adj_le ha) ih₂ ih₁

theorem Piece.error (h : Piece S₀ n A) (hs : ∀ B, S₀ B → S₀ Bᴴ) (ha : ‖A‖ ≤ 1) :
    Piece S₀ (n+2) (errorTerm A) :=
  (Piece.one _).minus (.prod (adj_le (ha.trans (by norm_num))) (ha.trans (by norm_num)) (h.star hs) h)

theorem Piece.factor (h : Piece S₀ n A) (hs : ∀ B, S₀ B → S₀ Bᴴ) (ha : ‖A‖ ≤ 1) :
    Piece S₀ (n+3) (Azimuth.factor A) :=
  .plus _ (by rw [Complex.norm_real,Real.norm_eq_abs]; norm_num) (.one _) (h.error hs ha)

theorem units (hs : ∀ B, S₀ B → S₀ Bᴴ) (hm : S₀ A) (ha : ‖A‖ ≤ 1) (n : ℕ) :
    Piece S₀ (4*n) (unit A n) := by
  induction n with
  | zero => rw [unit_zero]; exact .atom hm
  | succ n ih =>
    rw [unit_succ,Nat.mul_succ]
    exact .prod ((unit_le ha _).trans (by norm_num)) (factor_le (unit_le ha _))
      (ih.inc (by omega)) (ih.factor hs (unit_le ha _))

end XY.Square.Azimuth
