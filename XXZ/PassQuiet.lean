module

public import XXZ.PassPositive
public import XXZ.BootControl

/-!
# A positive lower bound under finite covariance tests with fixed positive source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder
open XY.Square.Tile

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}

theorem fit_patch (w : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, 2^N ≤ Cut.len k ∧ w*Cut.len k ≤ Bootstrap.pad N := by
  filter_upwards [eventually_ge_atTop 128,eventually_ge_atTop w] with N hn hw
  obtain ⟨k,hl,hu,_⟩ := Tile.cover N
  refine ⟨k,?_,?_⟩
  · rw [Cut.len,heights]
    exact Nat.pow_le_pow_right (by decide) hl
  rw [Cut.len,heights]
  apply (Nat.mul_le_mul_right _ (hw.trans ((Nat.lt_pow_self (by decide)).le : N ≤ 2^N))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega : N + power k ≤ 50*N)

theorem rigidity (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ {L h E} {ψ : Wave (Site L)}
      {g : SwapTail.Test (Site L)} {a : ℝ},
      0 < h → h ≤ 1 → FieldGround t K μ h E L ψ → 1 ≤ (2:ℝ)^N*h →
      Bootstrap.pad N ≤ L → Quiet ψ δ C (Bootstrap.pad N) → 0 ≤ a →
      (∀ i, strain ψ g i ≤ a^2) → (∀ x, h*debit ψ g (flipPerm x) ≤ a^2) →
      b ≤ a := by
  obtain ⟨l,hr,hl⟩ := ((ready_at hd C 1).and (eventually_ge_atTop 16)).exists
  have hl' : 0 < l := by omega
  let n := l^2
  let d₀ := 2^l
  have hn : 0 < n := by unfold n; positivity
  have hd₀ : 0 < d₀ := by unfold d₀; positivity
  have hcnt : 5001 ≤ (8*δ)^2/24*↑(n:ℕ) := by
    apply le_trans _ hr.count
    have h : (16:ℝ) ≤ l := by exact_mod_cast hl
    push_cast; linarith
  obtain ⟨b,hb,hv⟩ := positive ht hk μ hd hcnt hn hd₀
  refine ⟨b,hb,?_⟩
  filter_upwards [fit_patch (d₀*n),eventually_ge_atTop (32*n*(d₀*n)),
    eventually_ge_atTop (8*(d₀*n))] with N hN hs hR
  obtain ⟨k,hk',hw⟩ := hN
  intro L h E ψ g a hh hh' hg hh₀ hL hq ha hi hF
  have hr' := (hq.restrict hw).plan hl' (hw.trans hL) hc hr.rows hn
  have hn' : N ≤ 2^N := (Nat.lt_pow_self (by decide)).le
  have hu : N ≤ Bootstrap.pad N := le_trans (by omega : N ≤ 50*N+1) (binary _)
  refine hv hh hh' hg ((hs.trans hn').trans hk') ((hR.trans hu).trans hL) ⟨_,_,hr'⟩ ha hi ?_
  intro x
  apply le_of_mul_le_mul_left _ hh
  apply (hF x).trans
  have he : (2:ℝ)^N ≤ (Cut.len k:ℝ) := by exact_mod_cast hk'
  have hk'' := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=N)).trans he
  rw [mul_pow,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (hh₀.trans (by
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_right (he.trans (le_self_pow₀ hk'' (by decide))) hh.le))

end XY.Square.Pass
