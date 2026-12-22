module

public import XXZ.TimeTransfer

/-!
# Spatially periodic Néel states cluster in imaginary time
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

open Pulse.Iso
variable {q : Selection.Box t K μ} {p : Selection.Series t K μ η}

theorem move (hk : Zone t K) (ha : ∀ i, PureField (p.p i))
    (he : ∀ i, Symmetry R t K μ (p.p i).L) (hr : Changes R)
    (hw : Selection.AlignedState t K μ η) : TimeCluster t K μ (R η) := by
  obtain ⟨P,hm,hp⟩ := orbit ha hk
  let H (s) := both R (slice P s)
  refine ⟨fun u s => H s u,⟨hp.start hr he,?_⟩,?_⟩
  · intro u v s hs
    constructor
    · have ht := hr.both_cont.continuousAt.tendsto.comp (hp.slice_limit hs)
      apply le_of_tendsto' (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht u) v).norm
      intro i
      obtain ⟨U,hu,_,hx⟩ := he i
      exact rotated_bound (ha i) hk hu hx hs _ _
    have hd (u v : Word Cell) : HasDerivWithinAt (fun y => slice P y u v)
        (zeroSpeed t K μ (slice P s) u v) (Ici 0) s := (eqn hm u).deriv v s hs
    have ht := hr.both_deriv (slice P) hd u v
    rw [hp.speed hr he hs] at ht
    rw [identical]
    exact ht
  intro u v
  have h : Tendsto (slice P) atTop (𝓝 (fun u v => η u * η v)) :=
    tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mpr (decay ha hk hw hp u)
  have ht := hr.both_cont.continuousAt.tendsto.comp h
  rw [hr.product] at ht
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht u) v

theorem sphere (ht : 0 < t) (he : Minimizes t (2*t) (4*t) η)
    (hm : transverse η = M t (2*t) (4*t)) (hw : ω ∈ spinOrbit η) :
    TimeCluster t (2*t) (4*t) ω := by
  obtain ⟨a,b,z,hu,hz,rfl⟩ := mem_orbit.mp hw
  have hk := (abs_of_pos (by positivity : 0 < 2*t)).le
  obtain ⟨p,hp,hl⟩ := even_series ht hk he hm
  have hs (i) : Symmetry (action a b z) t (2*t) (4*t) (p.p i).L :=
    sphere_gate (hl i) hu hz t
  have hx := move ⟨ht,hk⟩ hp hs (action_changes a b z) (at_top_aligned ht hk he hm)
  simpa only [action,Function.comp_apply,ray,meridian] using hx

end Time

end XY.Square
