module

public import XXZ.RadiusRecord
public import XXZ.WideScalar
public import XXZ.TowerSimul

/-!
# Ultralimits with one polarized trial at the vanishing source scale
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

abbrev Index := ℕ

def outer : Ultrafilter Index := Ultrafilter.of atTop

theorem outer_le : (outer : Filter Index) ≤ atTop := Ultrafilter.of_le _

structure Domain (p : Parameters) : Prop where
  ht : 0 < p.1
  plane : |p.2.1| < 2*p.1 ∨ (p.2.1 = 2*p.1 ∧ p.2.2 ≠ 4*p.1)
  mag : 0 < magnetization p

theorem Domain.agree (h : Domain p) : Agree p.1 p.2.1 p.2.2 := by
  rcases h.plane with h₁|⟨hk,hn⟩
  · exact Selection.plane_agreement h.ht h₁ _
  rw [hk]
  exact field_agree h.ht hn

structure Path (p : Parameters) where
  domain : Domain p
  s : ℕ → ℝ
  pos : ∀ j, 0 < s j
  zero : Tendsto s atTop (𝓝 0)
  L : Index → ℕ
  z : Index → Parameters
  tol : ℕ → ℝ
  vanishes : Tendsto tol atTop (𝓝 0)
  frame : ∀ i, Frame p (z i) (s i) (tol i) (L i)

variable {l : Path p}

theorem Path.zone (l : Path p) (i) : Zone (l.z i).1 (l.z i).2.1 := (l.frame i).zone

theorem Path.close (l : Path p) : Tendsto l.z atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (l.frame i).near.le) l.vanishes

theorem Path.far (l : Path p) : Tendsto l.L atTop atTop :=
  Frame.far l.vanishes (fun i => (l.frame i).large)

def Path.env (l : Path p) : Regime outer p where
  road := ⟨l.L,l.z,l.far.mono_left outer_le,l.close.mono_left outer_le,Eventually.of_forall l.zone⟩
  s := l.s
  pos := Eventually.of_forall l.pos
  zero := l.zero.mono_left outer_le
  ht := l.domain.ht
  plane := l.domain.plane

theorem Path.prepared (l : Path p) : Prepared l.env := by
  intro ε he
  exact ((l.vanishes.mono_left outer_le).eventually (ge_mem_nhds he)).mono fun i hi =>
    ((l.frame i).relax hi (l.pos i) le_rfl).trial

def tolerance (m i : ℕ) := (1/((i:ℝ)+1))^(m+1)

theorem tol_pos (m i : ℕ) : 0 < tolerance m i := by unfold tolerance; positivity

theorem tol_limit (m : ℕ) : Tendsto (tolerance m) atTop (𝓝 0) := by
  simpa only [zero_pow (by omega : m+1 ≠ 0)] using!
    (show Tendsto (fun i : ℕ => 1/((i:ℝ)+1)) atTop (𝓝 0) from
      tendsto_one_div_add_atTop_nhds_zero_nat).pow (m+1)

theorem make_path (hp : Domain p) {s : ℕ → ℝ} {R L : ℕ → ℕ} {z : ℕ → Parameters}
    (h : ∀ i, Admissible p (z i) (L i) m (s i) (R i) (tolerance m i)) :
    ∃ l : Path p, l.s = s ∧ l.z = z ∧ l.L = L ∧ l.tol = tolerance m := by
  have hz : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun j => (h j).pos.le) (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_not_gt fun hc => ((budget_lower (h j).pos m (R j)).trans_lt (h j).price).not_ge
      (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1/(j+1:ℝ)) hc.le _)
  exact ⟨⟨hp,s,fun i => (h i).pos,hz,L,z,tolerance m,tol_limit m,fun i => (h i).frame⟩,
    rfl,rfl,rfl,rfl⟩

end XY.Square.Radius
