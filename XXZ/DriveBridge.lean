module

public import XXZ.DriveDrift

/-!
# Spatial selection followed by diagonal comparison at a common pulse rate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {𝒰 : Ultrafilter ι} {l : Road (𝒰 : Filter ι) p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def qualified : Set Parameters := {p | 0 < p.1 ∧ Suitable p}
def regular : Set Parameters := {p | p ∈ qualified ∧ 0 < magnetization p}

theorem zone_of (hp : p ∈ qualified) : Zone p.1 p.2.1 := by
  refine ⟨hp.1,?_⟩
  rcases hp.2 with h|⟨h,_⟩
  · exact h.le
  rw [h,abs_of_pos (by linarith only [hp.1] : 0 < 2*p.1)]

theorem agree_of (hp : p ∈ qualified) : Agree p.1 p.2.1 p.2.2 := by
  rcases hp.2 with h|⟨h,hu⟩
  · exact Selection.plane_agreement hp.1 h _
  rw [h]
  exact field_agree hp.1 hu

theorem away_trial (h : Trial d α) (x : ι → Cell) :
    Trial d (fun i => translate (l.L i) (-project (l.L i) (x i)) (α i)) := by
  constructor
  · simpa only [translate,move_mass] using h.unit
  simp only [cost_eq,translate_energy]
  simpa only [cost_eq,translate,move_mass] using h.low

theorem bridge_lower (hp : p ∈ qualified) (hn : View d N)
    (h : Trial d α) (hb : peakTrial d β) (he : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), magnetization p^2/4 - ε < mass (avg l N i *ᵥ α i) := by
  let a i := √(d.s i)
  have ha (i) : 0 < a i := Real.sqrt_pos.mpr (d.pos i)
  have hz : Tendsto a 𝒰 (𝓝 0) := by simpa [a] using d.zero.sqrt
  have he' : 0 < ε/3 := by positivity
  choose x hx using fun n => good_place ⟨trial_soft h,h.unit⟩ (agree_of hp)
    (square n) univ_nonempty.map he'
  have hw (n) : ∀ᶠ i in (𝒰 : Filter ι), 2 * block (N i) (seamCost (N i) (x n)) < ε/3 := by
    have hh := ((seamCost_limit (x n)).comp hn.big).const_mul 2
    rw [mul_zero] at hh
    exact hh.eventually (gt_mem_nhds he')
  obtain ⟨R,hR,hL,hj⟩ := diagonalize l.far (fun n =>
    (Band.fixed l hp.1 hp.2 hz n (stepSize_pos n)).and ((hx n).and (hw n)))
  have hs : Scope l R := ⟨hR,Eventually.of_forall hL⟩
  have hr : View d R := by
    refine view hs d ha (fun i => (stepSize_pos (R i)).le) ?_ (stepSize_zero.comp hR)
      (hj.mono fun _ hi => hi.1)
    exact hz.congr fun i => by
      rw [eq_div_iff (ha i).ne',← sq,show a i=√(d.s i) from rfl,Real.sq_sqrt (d.pos i).le]
  have hg := away_trial h (x ∘ R)
  have hh := (Band.compare hp.1 hr hn hg hb).masses (hg.flat.small.map (A₁:=avg l N) (D:=1)
    (Eventually.of_forall fun _ => wide_norm ..))
  filter_upwards [hj,h.unit,hh.eventually (ge_mem_nhds he')] with i hi hu hv
  have hd := drift_window (mem_bounded.mpr (inBox_bound hu)) (x (R i)) (N i)
  simp only [avg,Pin.Net.wide_value,← square_eq,drift_box,Function.comp_apply] at hv ⊢
  linarith only [hi.2.1,hi.2.2,hd,hv]

end XY.Square.Drive
