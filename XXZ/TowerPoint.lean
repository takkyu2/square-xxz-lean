module

public import XXZ.TowerPossible

/-!
# Identification of the optimal local transverse moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin.Net

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator ComplexOrder
open Selection

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {ι : Type} {U : Ultrafilter ι}
variable (q : Net U p)

theorem nonneg : 0 ≤ q.point := by
  have hp : Tests U (fun i => W (0:Site (q.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  exact (q.whole.order hp).bounds.1

theorem lower (h : Agree p.1 p.2.1 p.2.2) : magnetization p ≤ q.point := by
  by_contra! hh
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  have hp : Tests U (fun i => W (0:Site (q.L i))) 1 :=
    Eventually.of_forall fun _ => probe_W _
  obtain ⟨s,hs,hs'⟩ := (q.whole.order hp).below ha
  obtain ⟨c,r,n,hc,hr,hr',hn,hx⟩ := Tower.choose_degree (q.nonneg.trans ha.le) ha'
  let C := XY.Square.Near.magnitude p.1 p.2.1 p.2.2 + 1
  obtain ⟨R,hR,he⟩ := Tower.choose_window hr' n c C s
  have ht : Continuous (fun z : Parameters => XY.Square.Near.magnitude z.1 z.2.1 z.2.2) := by
    unfold XY.Square.Near.magnitude
    fun_prop
  have hu : ∀ᶠ i in (U : Filter ι), XY.Square.Near.magnitude (q.z i).1 (q.z i).2.1 (q.z i).2.2 ≤ C :=
    ((ht.tendsto p).comp q.tends).eventually (ge_mem_nhds (show
      XY.Square.Near.magnitude p.1 p.2.1 p.2.2 < C from lt_add_one _))
  obtain ⟨i,hz,hg,hl,hm,hd,hb⟩ := (q.zone.and (q.wave_ground.and
    ((q.far.eventually (eventually_ge_atTop R)).and
      ((q.radial h hR R).and (hu.and hs'))))).exists
  refine hb.not_ge (Tower.possible hz hg (q.wave_pos i) hl hs hc hn hx hr hm.le ?_).le
  refine le_trans ?_ he
  have hv := volume_pos R
  gcongr

theorem exact_point (ht : 0 < p.1) (h : Agree p.1 p.2.1 p.2.2) :
    q.point = magnetization p := le_antisymm (q.upper ht) (q.lower h)

end XY.Square.Pin.Net
