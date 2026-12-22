module

public import XXZ.TowerGain
public import XXZ.Upper

/-!
# Unperturbed positive ground vectors at varying parameters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin.Net

open Finset Matrix Ray Pulse.Iso
open scoped Matrix.Norms.L2Operator Selection ComplexOrder

variable {X Y : Type} {L k n m : ℕ} {t K μ α β γ h s E C r a b M₀ ε : ℝ}
  {p q : Parameters} {ω η : State} {ψ v : Wave (Site L)} {f : Site n ↪ Site L} {d : Bool}
variable {ι : Type} {U : Ultrafilter ι}
variable (q : Net U p)

def wave (i : ι) := modulus (vector (q.z i) (q.L i))

theorem wave_unit (i : ι) : mass (q.wave i) = 1 :=
  (mass_modulus _).trans (ground ..).1

theorem wave_pos (i : ι) : 0 ≤ q.wave i :=
  fun _ => Complex.nonneg_iff.mpr ⟨norm_nonneg _,rfl⟩

theorem wave_ground : ∀ᶠ i in (U : Filter ι),
    Ground (q.z i).1 (q.z i).2.1 (q.z i).2.2 (q.L i) (q.wave i) :=
  q.zone.mono fun _ hi => (ground ..).modulus hi.pos

theorem wave_limit :
    ∃ ω, Minimizes p.1 p.2.1 p.2.2 ω ∧ Tendsto (fun i => inBox (q.L i) (q.wave i)) U (𝓝 ω) := by
  let Y (i : ι) := averaged (q.L i) (q.wave i)
  have hu : bounded ∈ U.map Y := by
    change ∀ᶠ i in (U : Filter ι), Y i ∈ bounded
    exact Eventually.of_forall fun i => averaged_bound (q.wave_unit i)
  obtain ⟨ω,_,hw⟩ := bounded_compact.ultrafilter_le_nhds' _ hu
  have hv : Tendsto Y U (𝓝 ω) := hw
  have hi : TI ω := by
    refine ⟨limit_local hv ?_,limit_invariant hv (Eventually.of_forall fun _ => averaged_invariant _ _)⟩
    intro X _ f
    exact (q.far.eventually (project_eventually_injective f)).mono fun i hh =>
      averaged_restrict f (q.wave_unit i) hh
  refine ⟨ω,⟨hi,?_⟩,hv.congr' ((q.wave_ground.and q.zone).mono fun _ hi => hi.1.averaged_eq hi.2.pos)⟩
  intro η hη
  let error := fun i => (8 * |(q.z i).1| + 4 * |(q.z i).2.1|) / ((q.L i:ℝ)+3)
  have he : Tendsto error U (𝓝 0) :=
    (((q.tends.fst_nhds.abs.const_mul 8).add (q.tends.snd_nhds.fst_nhds.abs.const_mul 4))).div_atTop
      ((tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop).comp q.far)
  have ht := (energy_continuous.tendsto _).comp (q.tends.prodMk_nhds hv)
  have hk := (energy_continuous.tendsto _).comp
    (q.tends.prodMk_nhds (tendsto_const_nhds (x:=η)))
  have hl := le_of_tendsto_of_tendsto ht (hk.add he)
    (q.wave_ground.mono fun _ hg => hg.comparison hη)
  simpa using hl

end XY.Square.Pin.Net
