module

public import XXZ.GalePitch

/-!
# Finite choices of the timing parameters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {g Q H : ℕ}

structure Settings (K a : ℝ) (B g Q : ℕ) : Prop where
  roomFor : B^2*2 ≤ Q
  cost : 16*(B:ℝ)^3*K ≤ Q
  low : threshold K a B ≤ Real.log g

theorem settings (K a : ℝ) (B : ℕ) :
    ∃ g Q : ℕ, ∃ _ : NeZero g, ∃ _ : NeZero Q, Settings K a B g Q := by
  obtain ⟨g,hg⟩ := exists_nat_gt (Real.exp (threshold K a B))
  obtain ⟨n,hn⟩ := exists_nat_gt (16*(B:ℝ)^3*K)
  have hp := (Real.exp_pos _).trans hg
  have hu : 0 < g := by exact_mod_cast hp
  refine ⟨g,B^2*2+n+1,⟨hu.ne'⟩,⟨by omega⟩,by omega,?_,?_⟩
  · push_cast
    linarith [sq_nonneg (B:ℝ)]
  exact ((Real.lt_log_iff_exp_lt hp).mpr hg).le

theorem Settings.pitch (h : Settings K a B g Q) (h₁ : 1 ≤ (n:ℝ)*δ) (h₂ : (n:ℝ)*δ ≤ 2)
    (he : n=g*Q*H) : Pitch K δ B g Q H := by
  subst n
  exact ⟨h.roomFor,h.cost,by simpa using h₁,by simpa using h₂⟩

omit [NeZero N] in
theorem Settings.scheme (h : Settings K a B g Q) (hp : Sleet.Fits p n B) :
    Nonempty (Scheme p Q) :=
  Function.Embedding.nonempty_of_card_le (by rw [label_card hp,Fintype.card_fin];exact h.roomFor)

end XY.Square.Gale
