module

public import XXZ.CutChance

/-!
# Uniform truncation bands for all local transpositions of a fixed length
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}

def rare (n : ℕ) := ((2:ℝ)^n)⁻¹ ^ 4

def Bands (u : Wave X) (e : Perm X) (f : SwapTail.Test X) (D : ℝ) (m : ℕ) :=
  ∀ n ≥ m, ∃ P : Config X → Prop, Sure u (rare n) P ∧
    ∀ T, (∀ σ ∈ T, P σ) → ∑ σ ∈ T, SwapTail.jump u f e σ ≤ ((2:ℝ)^n * D)^2

theorem size_ge (n : ℕ) : n ≤ Tile.hops n := by
  have hi := Tile.binary n
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    have h : 2^(k+1) ≤ Tile.stride (k+1) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    unfold Tile.hops
    omega

theorem cutoff (ht : 0 < t) (K μ : ℝ) (R : ℕ) :
    ∃ m, ∀ {L h E} {ψ : Wave (Site L)} {F : Finset (Edge L)}
      {d : Perm (Site L)} {g : SwapTail.Test (Site L)} {D : ℝ},
      0 < h → h ≤ 1 → FieldGround t K μ h E L ψ → Run F R d →
      action ψ F g ≤ D^2 → Bands ψ d g D m := by
  have hn := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (32*Expansion.B t K μ/t))
  obtain ⟨m,hm⟩ := eventually_atTop.1
    (Tile.levels.and (Tile.log_diverges.eventually (hn.and (eventually_ge_atTop R))))
  refine ⟨m,?_⟩
  intro L h E ψ F d g D hh hh' hg hr hd n hnm
  let l := Nat.log 4 n
  obtain ⟨⟨k,hs⟩,hb,hl⟩ := hm n hnm
  have h₁ : 0 ≤ 32*Expansion.B t K μ := (by have := Expansion.B_pos t K μ; positivity)
  have h₂ : 32*Expansion.B t K μ ≤ 2^l*t := (div_le_iff₀ ht).mp hb
  have hp : 0 < Tile.cutoff n := by have := hs.budget; unfold Tile.cutoff; positivity
  have hc := control ht hh hh' hg hp
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (hs.mode ht h₁ h₂)
  have hv : R ≤ 2*Tile.hops l := by have := hl.trans (size_ge l); omega
  have he := (hr.increase hv).safe hc
  obtain ⟨P,hP,_,hF⟩ := he.exists_set
  have hx : 0 ≤ SwapTail.stepCost (Tile.multiplier l) (Tile.hops l) := by
    unfold SwapTail.stepCost; positivity
  refine ⟨P,hP.mono ?_ (fun _ h => h),?_⟩
  · apply (mul_le_mul hs.coef (hs.prob ht h₁ h₂) hc.nonneg (by positivity)).trans
    rw [rare,← div_eq_mul_inv,inv_pow,← one_div,div_le_div_iff₀
      (by positivity) (by positivity),one_mul,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  intro T hT
  apply (hF g T hT).trans
  rw [mul_pow ((2:ℝ)^n) D 2]
  exact mul_le_mul (hs.coef.trans (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)) (by decide : (2:ℕ) ≠ 0))) hd
    (action_pos ..) (sq_nonneg _)

end XY.Square.Pass
