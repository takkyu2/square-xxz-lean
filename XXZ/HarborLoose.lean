module

public import XXZ.HarborLinks

/-!
# Exponential cost per candidate spanning component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {b : Layout L N} {l : ℕ} {x : I → p.Blocks}
  {A : Tags p} {m e : ℝ} {M : ℕ}

theorem loose_bound [Nonempty I] (H : Deck b t K δ a c M)
    (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
    (ha : 0 < a) (hl : 1 ≤ l) (hm : 2*e < m) (hv : Dawn.Separate p x)
    (hw : ∑ u : Story L N, Crown.weight t K δ u ≤ Z)
    (hh : Dawn.Collection H.R (Crown.weight t K δ) Z 20000 l A)
    (hf : Rare (Crown.weight t K δ) Z (500*l) (fault m e A))
    (Y : Story L N → I → Mark L N) :
    event (Crown.weight t K δ) (loose A x Y m e δ c) ≤
      2 * (Z * Real.exp (-(chance a M * ((Fintype.card I:ℝ)*l/2)))) := by
  obtain ⟨J,inst,hne,B,hB,h₁,h₂⟩ := hh
  have hw' (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hz := (sum_nonneg (s:=univ) fun u _ => hw' u).trans hw
  have hh' := deficit_cost hw' hz hl (le_refl 20000) h₂ hv hB hf
  exact avoid ht hk hd hs ha (by positivity) hz hw
    (fun u => (choose_cost H h₁ hv Y u).1) (fun u => (choose_cost H h₁ hv Y u).2)
    hh' (fun _ => loose_witness H h₁ hv hm hd)

end XY.Square.Harbor
