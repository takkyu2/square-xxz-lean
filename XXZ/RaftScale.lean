module

public import XXZ.RaftLag

/-!
# Counting drops at all intermediate widths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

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

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

def band (M : Board L N) (B k : ℕ) (a c : ℝ) :=
  ∀ R : ℕ, B ≤ R → R ≤ Dawn.scale B k →
    Kite.Scale L N M.n R M.β M.d a ∧ c*8^(k+1) ≤ Kite.rate R a

theorem sub_band (h : band M B (k+1) a c) :
    band M (2*B) k a (8*c) := by
  intro R hR hr
  have he : Dawn.scale (2*B) k = Dawn.scale B (k+1) := by
    rw [Dawn.scale,Dawn.scale,pow_succ];ring
  rw [he] at hr
  obtain ⟨hu,hv⟩ := h R (by omega) hr
  exact ⟨hu,by rw [pow_succ' _ (k+1)] at hv; linarith⟩

theorem routed (t : Tower k q r) (h : Split p q) (hp : Sleet.Fits p M.n B)
    (hb : 0 < B) (hh : band M B (k+1) a c) (hc : 2 ≤ c) :
    Rare M.weight M.norm (8*c) (fun i u => ∃ j, Kite.flag h a j u ∧ t.up j = i) := by
  have : NeZero B := ⟨hb.ne'⟩
  obtain ⟨hs,he⟩ := hh B le_rfl (by unfold Dawn.scale; exact Nat.le_mul_of_pos_left _ (by positivity))
  rw [pow_succ,pow_succ] at he
  have hg := mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 8^k)
  have hu : 1 ≤ (8:ℝ)^k := one_le_pow₀ (by norm_num)
  have hx := mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ c)
  refine Dock.route_tower M.hw M.hz (E:=Kite.flag h a) (Kite.drift hs hp h) t ?_
    (route_fee (by linarith)) (by linarith)
  unfold Kite.rate; positivity

end XY.Square.Raft
