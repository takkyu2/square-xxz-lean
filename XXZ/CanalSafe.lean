module

public import XXZ.CanalStop

/-!
# Realizing a flux without losing the free-component entropy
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

variable (ho : 2 ∣ L+3) (D : Fin N → Gate L)

def Balanced (δ : ℝ) (u : Story L N) :=
  ∀ v w φ, Accepts D u v w → Crown.Valid u φ → Stops D u φ →
    profit ho D δ u (mixIn v φ) (mixIn w (step φ)) = profit ho D δ u v w

theorem realize {v w : Film L N} (h : Balanced ho D δ u) (hv : Accepts D u v w)
    (ha : a ≤ profit ho D δ u v w) : Realized ho D δ u a := by
  let A := affected D u
  let f (r : ↥Aᶜ → Bool) (j : Component u) := if hj : j ∈ Aᶜ then r ⟨j,hj⟩ else false
  let c (r : ↥Aᶜ → Bool) := color u (f r)
  refine ⟨A,affected_le D u,fun r => (mixIn w (step (c r)),mixIn v (c r)),?_,fun r =>
    ⟨toggle hv (valid_color u (f r)),?_⟩⟩
  · intro r s he
    have hc : c r = c s := funext fun i => combine_inj (v i) (congrFun (congrArg Prod.snd he) i)
    have hf : f r = f s := (colors u).injective (Subtype.ext hc)
    funext j
    simpa only [f,dite_eq_left j.property] using congrFun hf j.val
  · have ht : Stops D u (c r) := stopped D u (f r) fun j hj => dite_eq_right (by
      simpa only [mem_compl,not_not] using hj)
    exact ha.trans_eq (h v w (c r) hv (valid_color _ _) ht).symm

end XY.Square.Canal
