module

public import XXZ.CanalSpan

/-!
# The ring expansion with a second color read at every step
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

variable (D : Fin N → Gate L)

/-- The two colors read on either side of the horizontal part of a time step. -/
def filmValue (t K δ : ℝ) (u : Story L N) (w v : Film L N) :=
  ∏ i : Fin N, value (D i) t K δ (u i) (v i) (w i) (v (i+1))

theorem filmValue_nn (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (u : Story L N) (w v : Film L N) :
    0 ≤ filmValue D t K δ u w v :=
  prod_nonneg fun _ _ => value_nn _ ht hk hd ..

theorem expand (t K δ : ℝ) :
    ∑ v : Film L N, ∏ i : Fin N, span (D i) t K δ (v i) (v (i+1)) =
      ((∑ u : Story L N, ∑ w : Film L N, ∑ v : Film L N,
        filmValue D t K δ u w v:ℝ):ℂ) := by
  simp_rw [span_entry,← Complex.ofReal_prod,Fintype.prod_sum]
  let e : (Fin N → Letter L × Config (Site L)) ≃ Story L N × Film L N :=
    ⟨fun r => (fun i => (r i).1,fun i => (r i).2),
      fun p i => (p.1 i,p.2 i),fun _ => rfl,fun _ => rfl⟩
  rw [← Complex.ofReal_sum,sum_comm]
  apply congrArg Complex.ofReal
  rw [← Fintype.sum_prod_type (fun x : Story L N × Film L N =>
    ∑ v : Film L N, filmValue D t K δ x.1 x.2 v)]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end XY.Square.Canal
