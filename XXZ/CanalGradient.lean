module

public import XXZ.CanalVoltage

/-!
# Unchanged edge error under a free color toggle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)
variable {d : Gate L} {l : Letter L} {a b c : Config (Site L)}

def Gradient (d : Gate L) (H : Edge L → ℝ) (B : Site L → ℝ) :=
  ∀ e, (e,true) ∉ d.cut → H e = B e.1 - B (tip e)

def Linear (d : Gate L) (ho : 2 ∣ L+3) (Q : Site L → ℝ) (H : Edge L → ℝ) :=
  (∀ σ, d.V (dye ho σ) = dot ho Q σ) ∧
    (∀ e σ, d.f e (dye ho σ) = H e * current ho σ e.1)

theorem flux_uncut {B : Site L → ℝ} {H : Edge L → ℝ} {Q : Site L → ℝ}
    (hl : Linear d ho Q H) (hg : Gradient d H B)
    (h : Paired l σ τ) (hn : ∀ m, l = some m → m ∉ d.cut) :
    amount d l (dye ho σ) (dye ho τ) = dot ho B σ - dot ho B τ := by
  cases l with
  | none =>
    have he : σ = τ := h
    simp [amount,he]
  | some m =>
    rcases m with ⟨e,_|_⟩
    · have he : σ = τ := h.2.2
      simp [amount,he]
    rw [amount,ite_eq_right (hn _ rfl),hl.2,hl.2,hg e (hn _ rfl),
      dot_pair ho B (e:=e) h.1 h.2.1 h.2.2,mul_sub]

end XY.Square.Canal
