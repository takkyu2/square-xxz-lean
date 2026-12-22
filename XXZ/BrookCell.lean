module

public import XXZ.BrookEstimate

/-!
# Weighted cell probes and traversals in the uncolored Gibbs measure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {v : ℝ} {A : p.Blocks → Prop}

theorem cell_charge (hs : Sound ho (1/2) (1+d) β a N)
    (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n) (hb : 0 < β)
    (hd : 0 ≤ d) (he : Even B) (ha : 0 ≤ a) (f : p.Blocks → ℝ)
    (hv : ↑(tally A) ≤ v) (hj : ∀ j, ↑(tally (jump p f j)) ≤ s)
    (hf : ∀ i, |f i| ≤ a) (hz : ∀ i, ¬A i → f i = 0) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (estimate L B a d v s) (fun u => full ho u (dt N*β) (f ∘ loc p)) := by
  let Q (i : Fin N) (x : Site L) := f (zone p i x)
  have hh : BandTest (A ∘ loc p) (f ∘ loc p) Q a := by
    refine ⟨fun i x hx => congrArg f (zone_dimer p (hp.x.symm ▸ he) i x hx),
      fun i x => hf _,fun i x => hz _,fun _ _ _ _ h => h⟩
  exact (charge hh hs hd hb ha).raise (Crown.moment_pos ..).le
    (grid_bill hp ht hb hd A f hv hj)

theorem cell_cross (hs : Sound ho (1/2) (1+d) β a N)
    (hp : Sleet.Fits p n B) (ht : Sleet.Tempo β N n)
    (hb : 0 < β) (hd : 0 ≤ d) (ha : 0 ≤ a) (hc : 0 ≤ c) (T : p.Blocks → Option Bool)
    (hv : ↑(tally A) ≤ v) (hj : ∀ j, ↑(tally (jump p T j)) ≤ s)
    {P : Fin N → Site L → ℝ} (hr : Ramp (A ∘ loc p) (T ∘ loc p) P (dt N*β) a c) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (estimate L B a d v s) (fun u => 2*c*(marked u (T ∘ loc p)).card) :=
  (crossings hr hs hd hb ha hc).raise (Crown.moment_pos ..).le
    (grid_bill hp ht hb hd A T hv hj)

end XY.Square.Brook
