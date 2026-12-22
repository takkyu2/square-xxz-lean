module

public import XXZ.FacetBlock

/-!
# From fully tiled magnetization tests to simultaneous component estimates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

namespace Layout

variable (p : Layout L N)

variable {m ε s : ℝ}

def failed (m ε : ℝ) (i : p.Blocks) (u : Story L N) :=
  ¬Dominant m ε (p.assignment u i)

theorem label_bound (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hs : 0 ≤ s)
    (hv : 0 ≤ s/2 - 2*Real.log 2) (hp : Precision m ε)
    (hf : p.Tails t K β m ε s) :
    Rare (Crown.weight t K β) (Crown.moment t K 0 (N*β) L)
      ((s/2-2*Real.log 2)*(1/16)-Real.log 2) (p.failed m ε) := by
  have he := p.tails_join ht hk hb hs hf
  have h := he.condition (Crown.moment_pos ..).le hv
    (fun u : Story L N => (Crown.weight_pos ht hk hb u).le)
    (fun u f => paint p.parity (color u f)) (weighted p.parity ht hk hb.le) (1/16)
  simp only [hit,view_eq] at h
  refine h.restrict (fun u => (Crown.weight_pos ht hk hb u).le)
    (Crown.moment_pos ..).le le_rfl ?_
  intro i u hu
  exact le_of_not_gt fun hn => hu (Stable.dominant hn hp)

end Layout

end XY.Square.Facet
