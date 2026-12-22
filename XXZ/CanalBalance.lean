module

public import XXZ.CanalJoin

/-!
# Telescoping a scalar potential around every uncut component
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
variable {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

theorem balance (hl : ∀ i, Linear (D i) ho (Q i) (H i))
    (A B : Fin N → Site L → ℝ)
    (he : ∀ i x, δ * Q i x = A i x - B i x)
    (ha : ∀ i x, x ∉ (D i).slots → B i x = A (i+1) x)
    (hg : ∀ i, Gradient (D i) (H i) (B i)) (u : Story L N) :
    Balanced ho D δ u := by
  intro v w φ hv hφ hs
  let f (i : Fin N) := dot ho (A i) (combine (v i) (φ i)) - dot ho (A i) (v i)
  apply sub_eq_zero.mp
  rw [profit,profit,← sum_sub_distrib]
  refine Eq.trans (b:=∑ i, (f i - f (i+1))) (sum_congr rfl fun i _ => ?_) ?_
  · have hc := conserved ho (hl i) (hg i) (hv i) (hφ i) (hs.2 i)
    have ht := temporal ho (hv i).1 (ha i) (hs.1 i)
    dsimp only [work,mixIn,step,f]
    rw [(hl i).1,(hl i).1,time_change ho (he i),time_change ho (he i)]
    linarith only [hc,ht]
  rw [sum_sub_distrib,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : Fin N)) f).symm

end XY.Square.Canal
