module

public import XXZ.IceMark

/-!
# Conditional label estimate for any translate of a tiling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ice

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls Sleet

variable [NeZero N] {ho : 2 ∣ L+3}

variable {m e : ℝ} {B n : ℕ} [NeZero n] [NeZero B] {p : Layout L N}

def fee (s : ℝ) := (s/2-2*Real.log 2)*(1/16)-Real.log 2

theorem label (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hs : 0 ≤ s)
    (hv : 0 ≤ s/2 - 2*Real.log 2) (hp : Precision m e)
    (hf : p.Tails t K β m e s) (h : Fits p n B) (z : Mark L N) :
    Rare (Crown.weight t K β) (Crown.moment t K 0 (N*β) L)
      (fee s) (fun i => bad (n*B) B m e (pin p i+z)) := by
  have he := p.tails_join ht hk hb hs hf
  have hh := he.condition (Crown.moment_pos ..).le hv
    (fun u : Story L N => (Crown.weight_pos ht hk hb u).le)
    (fun u f => paint p.parity (spin z (color u f))) (slide_weighted p.parity z ht hk hb.le) (1/16)
  simp only [Layout.hit,view_spin] at hh
  refine hh.restrict (fun u => (Crown.weight_pos ht hk hb u).le)
    (Crown.moment_pos ..).le le_rfl ?_
  intro i u hu
  rw [← shift_bad p z u i h] at hu
  exact le_of_not_gt fun hn => hu (Stable.dominant hn hp)

end XY.Square.Ice
