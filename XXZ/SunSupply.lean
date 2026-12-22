module

public import XXZ.SunLarge

/-!
# Simultaneous capture on a coarse mesh
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {j g Q H : ℕ} {m e : ℝ}

theorem duration (hh : Tempo β N n) :
    1 ≤ (n:ℝ)*(Disk.dt N*β) ∧ (n:ℝ)*(Disk.dt N*β) ≤ 2 := by
  have hN : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0 : (n:ℝ)*(Disk.dt N*β)*N = β*n := calc
    _ = (N*(Disk.dt N*β))*n := by ring
    _ = _ := by rw [Frost.time_total]
  constructor
  · apply le_of_mul_le_mul_right _ hN
    rw [one_mul,h0]
    exact hh.low
  apply le_of_mul_le_mul_right _ hN
  rw [h0]
  exact hh.high

theorem supply [NeZero B] [NeZero g] [NeZero Q] [NeZero H] [NeZero n]
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (he : 0 < e) (hm : 100*e < m)
    (hB : 2 ≤ B) (hs : Gale.Settings K (8*20000) B g Q)
    (hl : Large K (Harbor.chance (Gale.power t K g Q) (totalWishes B g)) B j)
    (hf : Fine t K (Disk.dt N*β) L)
    (hL : Dawn.Levels n B (2*j) m e 20000
      (Crown.weight t K (Disk.dt N*β) (L:=L) (n:=N)) (Crown.moment t K 0 β L))
    (hh : Tempo β N n) (hr : Sleet.Fits p n (Dawn.scale B (2*j))) (heq : n=g*Q*H)
    (hg : (Disk.dt N*β)*(budget t K β L + demand*(β*volume L)) ≤ Gale.room g Q) :
    ∃ G, Region.sparse t K β p G := by
  have hd := Frost.dtpos hb N
  have hw (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hz := (Crown.moment_pos t K 0 β L).le
  obtain ⟨b,A,hb',hA,hd'⟩ := Dawn.inspect hw hz (by norm_num) he (by linarith) hL hr
  have hw0 : Gale.law t K (Disk.dt N*β) L N (Crown.moment t K 0 β L) := total_le hA
  obtain ⟨h₁,h₂⟩ := duration hh
  obtain ⟨V,hV⟩ := Gale.make hw0 ht hk hd (by norm_num) hB hs hb' h₁ h₂ heq
  have hA' := hA.restrict hw hz hl.rate.2 (G:=fault m e A) (fun _ _ => id)
  have hi : 1 ≤ (scale B (2*j):ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (scale B (2*j)))
  refine ⟨A,together hw hz (hA'.restrict hw hz hl.rate.1 (fun _ _ => id))
    (high hw0 ht hk hd demand_pos hr h₂ hi hl.count)
    (lightly hw0 ht hk hb demand_pos hr hh hg) ?_⟩
  exact dodge V ht hk hd hf (Gale.power_pos hk _ _) (one_le_pow₀ (by decide)) (by linarith)
    hr hw0 (hd' _ hV) hA' demand_pos hl.entropy

end XY.Square.Sun
