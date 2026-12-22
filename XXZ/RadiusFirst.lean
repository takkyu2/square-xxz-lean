module

public import XXZ.RadiusPath

/-!
# Extracting first violations and imposing all smaller good radii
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

structure First (l : Path p) (R : ℕ → ℕ) (t c : ℝ) (m : ℕ) (w : Index → Cell) : Prop where
  record : ∀ j, Record p (l.z j) (l.L j) t c m (l.s j) (R j) (l.tol j)
  size : ∀ i, Reach.span (w i) ≤ R i
  large : ∀ i, threshold p t c ≤ probe (l.z i) (l.s i) (l.L i) (w i) t

theorem first_exists (hp : Domain p) (hu : ¬ Uniform p t c m) :
    ∃ l : Path p, ∃ R w, First l R t c m w := by
  choose z L s R hr using fun j => record_exists hu (tol_pos m j)
  obtain ⟨l,e₁,e₂,e₃,e₄⟩ := make_path hp (fun j => (hr j).toAdmissible)
  subst s z L
  have hh (i) : ∃ v, Reach.span v ≤ R i ∧ threshold p t c ≤ probe (l.z i) (l.s i) (l.L i) v t := by
    have hb := (hr i).bad
    unfold Good at hb
    push Not at hb
    exact hb
  choose w hw hq using hh
  exact ⟨l,R,w,by rw [e₄]; exact hr,hw,hq⟩

theorem First.far (h : First l R t c m w) (ht : Network.Test p t c) :
    Tendsto (fun i : Index => R i) outer atTop := by
  apply tendsto_atTop_mono h.size
  exact escapes l.env l.domain.mag ht (Eventually.of_forall h.large)

theorem First.high (h : First l R t c m w) :
    c*t^2 ≤ Network.signal l.env (marks l.env w) t 1 := by
  have hh := ge_of_tendsto (probe_one l.env l.domain.mag w t) (Eventually.of_forall h.large)
  exact le_of_add_le_add_left (le_of_mul_le_mul_right hh l.domain.mag)

end XY.Square.Radius
