module

public import XXZ.AimFields

/-!
# The finite variational identity in the real occupation basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Aim

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso
open Faint Ray Disk Upper Ribbon

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E r₁ r₂ ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {z : ℂ} {a₁ a₂ : X}
variable {P : Marks X} {J : Marks (Site L)}

def Marks.score (J : Marks (Site L)) (q : Parameters) (r t : ℝ) (u : Wave (Site L)) :=
  -r * cost q u + J.stack (light u) + t * J.delta u

def Marks.value (J : Marks (Site L)) (q : Parameters) (r : ℝ) :=
  Ribbon.top (J.offset q r) J.diff

theorem as_score (q : Parameters) (r t : ℝ) (J : Marks (Site L)) (hv : mass u = 1) :
    (ev u (beam (J.offset q r) J.diff t)).re = J.score q r t (Ray.quarter u) := by
  rw [Ribbon.eval,diff_eval,Marks.offset,ev_add,Complex.add_re,bias_eval,ev_smul,
    Complex.re_ofReal_mul,gen_ev q hv,Marks.score,cost_eq,quarter_energy,quarter_norm,hv]
  ring

theorem value_at (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ) :
    ∃ u, mass u = 1 ∧ J.value q r t = J.score q r t u := by
  have h := lane hq hr J
  obtain ⟨u,hu,he⟩ := (peak_spec (Ribbon.herm h.hermA h.hermB t)).2
  exact ⟨Ray.quarter u,(quarter_norm _).trans hu,he.symm.trans (as_score q r t J hu)⟩

theorem value_ge (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) (t : ℝ)
    (hu : mass u = 1) : J.score q r t u ≤ J.value q r t := by
  obtain ⟨v,rfl⟩ := quarter_surjective _ u
  rw [quarter_norm] at hu
  have h := lane hq hr J
  rw [← as_score q r t J hu]
  exact (peak_spec (Ribbon.herm h.hermA h.hermB t)).1 v hu

theorem value_lift (hq : Zone q.1 q.2.1) (hr : 0 ≤ r) (J : Marks (Site L)) :
    Ribbon.Lift Ribbon.band (J.value q r) :=
  (lane hq hr J).lift band_open band_sc (fun _ hz => band_flip hz)

theorem delta_bound (P : Marks X) (hv : mass v = 1) : |P.delta v| ≤ 2 := by
  unfold Marks.delta
  exact (abs_sub ..).trans ((add_le_add (shade_bound _ _) (shade_bound _ _)).trans (by
    rw [hv]; norm_num))

theorem stack_bound (P : Marks X) (hv : mass v = 1) : |P.stack (light v)| ≤ 4 := by
  have hh (x : X) := abs_le.mp ((light_bound v x).trans_eq hv)
  rw [abs_le]
  constructor
  · refine le_trans ?_ (P.lower (a:=-1) (hh _).1 (hh _).1 (fun _ _ => (hh _).1))
    linarith [(total_mem P.n).2]
  refine (P.upper (fun x => (hh x).2)).trans ?_
  simpa using (total_mem P.n).2

end XY.Square.Aim
