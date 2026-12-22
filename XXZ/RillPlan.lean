module

public import XXZ.RillTab

/-!
# Restricting the hierarchy and pricing the compact dual flow
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

theorem large (k : ℕ) : Whirl.rim k ≤ Cut.len (k+1) := by
  have hl : 3 ≤ fan k :=
    le_trans (by decide : 3 ≤ 64) ((Nat.le_mul_of_pos_right 64 (by positivity : 0 < 2^k)).trans
      (Cut.fan_big k))
  rw [Whirl.rim,Cut.len,Cut.len,units,mul_comm 3]
  exact Nat.mul_le_mul_left _ hl

theorem smaller {U : Point → Finset (Site L)} {r c : ℕ → ℝ}
    (hp : Plan ψ δ U (Tile.Grid (Cut.len (k+1))) n fan (k+1) r c)
    (he : Whirl.rim k = m+1) : Plan ψ δ U (Tile.Grid (m+1)) n fan k r c := by
  have hs : m+1 ≤ Cut.len (k+1) := he ▸ large k
  have hh (i) (hi : Tile.Grid (m+1) i) : Tile.Grid (Cut.len (k+1)) i :=
    ⟨hi.1.trans_le hs,hi.2.trans_le hs⟩
  exact ⟨fun i hi => hp.size i (hh i hi),fun i hi => hp.magnet i (hh i hi),
    fun i hi => hp.initial i (hh i hi),fun j hj i l hi hl =>
      hp.separate j (by omega) i l (hh i hi) (hh l hl),
    fun j hj => hp.cost j (by omega),fun j hj => hp.total j (by omega)⟩

theorem pay (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ)
    (hn : 10001 ≤ (8*δ)^2/24*n) (hn' : 0 < n) (hd₀ : 0 < d₀)
    {r c : ℕ → ℝ} (hp : Plan ψ δ (cloud L d₀ n) (Tile.Grid (Cut.len (k+1))) n fan (k+1) r c)
    (hf : Fits A d₀ n (Whirl.rim k) k) (hC : 0 < C) (ha : 0 ≤ a)
    (hc : Transport ψ δ A (4*(d₀*n)) g (C*a)) : floor C n ≤ a := by
  have he := Whirl.rim_eq k
  conv at hf => arg 4; rw [he]
  have hh' := Whirl.clear_all (smaller hp he) ht hk hh hg hd hn
  have he' := Whirl.cost hg.unit hh' he (readout ψ δ d₀ n A g)
    (ha:=show (1:ℝ) ≤ ↑(d₀*n:ℕ) by exact_mod_cast (Nat.mul_pos hd₀ hn' : 1 ≤ d₀*n))
  exact algebra hC hn' ha he
    (he'.trans (mul_le_mul_of_nonneg_left (tab_bound hd₀ hc hf) (by norm_num)))

theorem length_limit : Tendsto Cut.len atTop atTop := by
  have hx : StrictMono Cut.len := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (show Cut.len k < Whirl.rim k by
      have := Whirl.len_pos k; unfold Whirl.rim; omega) (large k)
  exact hx.tendsto_atTop

def heightN (B k : ℕ) := 8*B*Cut.len k

theorem height_limit (hB : 0 < n) : Tendsto (heightN n) atTop atTop := by
  refine tendsto_atTop_mono (f:=Cut.len) (fun k => ?_) length_limit
  exact Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*n)

end XY.Square.Rill
