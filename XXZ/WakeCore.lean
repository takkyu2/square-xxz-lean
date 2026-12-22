module

public import XXZ.WakeSelect

/-!
# The passage test required at the first scale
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

def core (M : Board L N) (l : ℕ) (y : ℝ) :=
  ∀ p : Layout L N, Sleet.Fits p M.n (radius l 0) → ∀ j, Tower j p M.p →
    ∃ F : Keel.Test L N, (∀ u U z, 0 ≤ F u U z) ∧ Rebate M F y ∧
      Rare M.weight M.norm (rank 0) (breaks M p (radius l 0) 1 (M.m-19*M.e) F)

structure Setup (M : Board L N) (l i : ℕ) (y : ℝ) : Prop where
  low : 0 < M.e
  high : M.e ≤ 1
  huge : big l M.e
  wide : Wide L N M.n M.B
  tall : (M.B:ℝ)^3 ≤ M.β
  time : M.mesh*M.n = 1
  tests : ∀ j ≤ i, ∀ R ≤ M.B, 0 < R → test L N j R M.β M.d M.e
  seed : core M l y

theorem Setup.down (h : Setup M l (i+1) y) : Setup M l i y :=
  { h with tests := fun j hj => h.tests j (by omega) }

theorem Setup.scale (h : Setup M l (i+1) y) (hr : radius l (i+1) ≤ M.B) :
    Raft.band M (radius l i) (span i) (tolerance M.e i) (100*rank (i+1)) := by
  rw [radius_next] at hr
  intro R hR hu
  have he := hu.trans hr
  exact ⟨⟨⟨M.scene.hd,M.scene.hb,h.time⟩,le_trans (by gcongr) h.tall,
    allowance_pos h.low _,allowance_lt h.high _,large_test h.huge hR,
    h.tests i (by omega) R he (lt_of_lt_of_le (by unfold radius; positivity) hR)⟩,
      sufficient h.huge hR⟩

end XY.Square.Wake
