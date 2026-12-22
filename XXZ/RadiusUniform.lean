module

public import XXZ.RadiusSmall

/-!
# Polynomial-radius suppression of the antisymmetric point-source response
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}
variable {l : Path p} {w : Index → Cell} {R : ℕ → ℕ}

theorem uniform (hp : Domain p) (ht : Network.Test p t c) (m : ℕ) :
    Uniform p t c m := by
  by_contra hu
  obtain ⟨l,R,w,h⟩ := first_exists hp hu
  have hh (i : Index) : |(w i).1| ≤ R i ∧ |(w i).2| ≤ R i := by
    simp only [← Int.natCast_natAbs]
    exact_mod_cast (max_le_iff.mp (h.size i))
  have he := (h.local_control ht).signal l.prepared hp.mag (h.far ht)
    (x:=fun i => (w i).1) (y:=fun i => (w i).2) (Eventually.of_forall hh) ht
  exact he.not_ge h.high

theorem Path.upper (l : Path p) {w : Index → Cell} {m : ℕ}
    (h : Tendsto (fun j => budget m (l.s j) (R j)) atTop (𝓝 0))
    (hw : ∀ i, Reach.span (w i) ≤ R i) (ht : Network.Test p t c) :
    Network.signal l.env (marks l.env w) t 1 ≤ c*t^2 := by
  obtain ⟨ε,he,hh⟩ := uniform l.domain ht m
  have hu : (2+Network.signal l.env (marks l.env w) t 1) * magnetization p ≤ threshold p t c := by
    apply le_of_tendsto (probe_one l.env l.domain.mag w t)
    filter_upwards [((h.mono_left outer_le).eventually (gt_mem_nhds he)),
      (l.vanishes.mono_left outer_le).eventually (ge_mem_nhds he)] with i hi ht'
    exact (hh (l.z i) (l.L i) (l.s i) (R i)
      ⟨l.pos i,hi,(l.frame i).relax ht' (l.pos i) le_rfl⟩ _ (hw i)).le
  exact le_of_add_le_add_left (le_of_mul_le_mul_right hu l.domain.mag)

end XY.Square.Radius
