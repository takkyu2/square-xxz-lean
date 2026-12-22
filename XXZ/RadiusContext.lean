module

public import XXZ.RadiusFixed

/-!
# Finitary tolerances for a moving family supplied with one polarized trial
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

structure Frame (p q : Parameters) (s ε : ℝ) (L : ℕ) : Prop where
  near : dist q p < ε
  large : 1/((L:ℝ)+1) < ε
  zone : Zone q.1 q.2.1
  trial : Polarized p q s ε L

theorem Frame.relax (h : Frame p q s ε L) (he : ε ≤ δ) (hs : 0 < s) (ha : s ≤ a) :
    Frame p q a δ L :=
  ⟨h.near.trans_le he,h.large.trans_le he,h.zone,h.trial.mono hs.le ha he⟩

theorem Frame.far {J : Type} {l : Filter J} {N : J → ℕ} {δ : J → ℝ}
    (hd : Tendsto δ l (𝓝 0)) (h : ∀ i, 1/((N i:ℝ)+1) < δ i) :
    Tendsto N l atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [hd.eventually (gt_mem_nhds (show (0:ℝ)<1/(m+1:ℝ) by positivity))] with i hi
  have hh := (h i).trans hi
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hh
  exact Nat.cast_le (α:=ℝ) |>.mp (by linarith)

theorem Frame.local (ht : 0 < p.1) (ha : Agree p.1 p.2.1 p.2.2) (hs : 0 < s) (he : 0 < ε) :
    ∃ (r : ℝ) (N : ℕ), 0 < r ∧ ∀ q : Parameters, dist q p < r → Zone q.1 q.2.1 →
      ∀ L ≥ N, Frame p q s ε L := by
  obtain ⟨r,N,hr,h⟩ := Pin.simultaneous ht ha 1 (lt_min (pow_pos hs 2) he)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds he))
  refine ⟨min r ε,max N m,lt_min hr he,?_⟩
  intro q hq hz L hL
  obtain ⟨hq,hq'⟩ := lt_min_iff.mp hq
  obtain ⟨hL,hL'⟩ := max_le_iff.mp hL
  exact ⟨hq',hm L hL',hz,Polarized.of_hit (h q hq hz L hL _) (min_le_left ..) (min_le_right ..)⟩

end XY.Square.Radius
