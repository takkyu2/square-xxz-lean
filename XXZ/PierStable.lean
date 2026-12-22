module

public import XXZ.PierCost

/-!
# The total norm allowance including cuts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) {S : Finset (Edge L)} {b h : Edge L → ℝ}
    (T : Finset (Record L)) (U : Finset (Site L))

def fee (t K a : ℝ) (S : Finset (Edge L)) (T : Finset (Record L)) :=
  6*(S.card*a^2) + 16*(∑ m ∈ T, Crown.rate t K m)

theorem valid (hb : RangeOn S a b) (hh : RangeOn S a h)
    (ht : 0 < t) (hk : 2*t < K) (h₁ : 1 ≤ K) (h₂ : K ≤ 2) (ha : 0 ≤ a) (ha' : 2*a ≤ 1) :
    Stable (probe ho b h T U).toFrame t K (fee t K a S T) := by
  have hp : 0 < K := by linarith
  have hc := spatial ho ht.le hp (forceAt ho b)
  refine stable _ ht hk (fun e => 2*|h e|) (fun e σ _ => varies ho b h T U e σ _)
    (fun e => by linarith only [ha',hh.le ha e]) hc ?_
  have he : RangeOn S a (forceAt ho b) := fun e => by rw [force_abs]; exact hb e
  have hx := mul_le_mul (show 2/K ≤ 2 by rw [div_le_iff₀ hp]; linarith)
    he.cost (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hm := premium_le (t:=t) hh h₂
  simp only [fee,toll,probe]
  linarith only [hx,hm]

end XY.Square.Pier
