module

public import XXZ.FerryDebit

/-!
# A local supply of opportunities pays for all selected loops simultaneously
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ferry

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {X : Mark L N → Prop} {F : Mark L N → ℝ}

def red (p : Layout L N) (S : Finset p.Blocks) (z : Mark L N) := loc p z ∈ S

theorem mesh (M : Board L N) : 0 < M.mesh := Frost.dtpos M.scene.hb N

theorem length (M : Board L N) : (M.n:ℝ)*M.mesh ≤ 2 := by
  rw [mul_comm,Board.mesh]
  simpa using M.scene.ht.duration 1

theorem width (M : Board L N) : 1 ≤ (M.n:ℝ)*M.mesh := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [mul_comm,Board.mesh,Disk.dt,mul_assoc,le_inv_mul_iff₀ hn,mul_one]
  exact M.scene.ht.low

theorem all_paid (h : M.layer W H f u) (hw : Wide L N M.n R)
    (hb : 0 < R) (hr : R ≤ M.B) (ha : 0 < a) (hf : ∀ z, 0 ≤ F z)
    (hs : Supply M.n R M.r.parity u (interesting M W H f u) X a F) :
    M.load W f u ≤ ∑ z, debit M.mesh a (red M.p (Dike.around M.p H)) X F z := by
  rw [sum_mark]
  refine cover (u:=u) hw (NeZero.pos _) hb (mesh M).le (length M) (debit_nn (mesh M).le ha hf)
    (mark_le M W f u) ?_
  intro z hz
  by_cases hx : loc M.p z ∈ Dike.around M.p H ∨ X z
  · exact .inl (debit_paid (mesh M).le ha hf hx)
  obtain ⟨hn,he⟩ := not_or.mp hx
  refine .inr ⟨fun i hi => (visit_mark h hz hn hr i hi).1,fun l hl => ?_⟩
  exact debit_power (mesh M).le ha (hs z he l hl (fun i hi =>
    (visit_mark h hz hn hr i (hl.stay hi)).2))

end XY.Square.Ferry
