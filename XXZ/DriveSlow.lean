module

public import XXZ.DriveBridge

/-!
# A slowly growing full window for each pulse clock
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

theorem slow_full (d : Clock l) (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1)
    (hu : UnitSoft l α) (he : 0 < ε) :
    ∃ N, View d N ∧ ∀ᶠ i in (𝒰 : Filter ι),
      magnetization p^2 - ε < size (avg l N i) (α i) := by
  let a i := √(d.s i)
  have ha (i) : 0 < a i := Real.sqrt_pos.mpr (d.pos i)
  have hz : Tendsto a 𝒰 (𝓝 0) := by simpa [a] using d.zero.sqrt
  obtain ⟨R,hR⟩ := eventually_atTop.1 (full_square ht hp l he)
  have hm (n) : ∀ᶠ i in (𝒰 : Filter ι),
      R ≤ n → magnetization p^2 - ε < length l n i (α i) := by
    by_cases h : R ≤ n
    · exact ((measure_limit hu n).eventually (lt_mem_nhds (hR n h _ hu))).mono fun _ hi _ => hi
    exact Eventually.of_forall fun _ hn => (h hn).elim
  obtain ⟨N,hN,hL,hj⟩ := diagonalize l.far (fun n =>
    (Band.fixed l ht (Or.inl hp) hz n (stepSize_pos n)).and (hm n))
  have hs : Scope l N := ⟨hN,Eventually.of_forall hL⟩
  refine ⟨N,view hs d ha (fun i => (stepSize_pos (N i)).le) ?_ (stepSize_zero.comp hN)
    (hj.mono fun _ hi => hi.1),?_⟩
  · exact hz.congr fun i => by
      rw [eq_div_iff (ha i).ne',← sq,show a i=√(d.s i) from rfl,Real.sq_sqrt (d.pos i).le]
  filter_upwards [hj,hN.eventually (eventually_ge_atTop R)] with i hi hn
  exact hi.2 hn

theorem view_lower (ht : 0 < p.1) (hp : |p.2.1| < 2*p.1) (hn : View d N)
    (h : Trial d α) (hb : peakTrial d β) (he : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι), magnetization p^2/4 - ε < mass (avg l N i *ᵥ α i) := by
  obtain ⟨R,hr,hm⟩ := slow_full d ht hp ⟨trial_soft h,h.unit⟩ he
  have ht' := Band.compare ht hr hn h hb
  have hh := ht'.masses (h.flat.small.map (A₁:=avg l N) (D:=1)
    (Eventually.of_forall fun _ => wide_norm ..))
  filter_upwards [hm,hr.inj,h.unit,(hr.ratio 2).eventually (ge_mem_nhds (half_pos he)),
    hh.eventually (ge_mem_nhds (show 0 < ε/4 by positivity))] with i h₀ hi hj hk hl
  have hs := (abs_le.mp (size_error (avg l R i) (α i))).2
  rw [hj,mul_one] at hs
  have ht'' : ‖adOp (avg l R i)ᴴ (avg l R i)‖ ≤ ε/2 := (Tower.normal hi).trans hk
  linarith only [hs,h₀,hl,ht'',he]

theorem view_window (ht : 0 < p.1) (hp : Suitable p) (hn : View d N)
    (h : Trial d α) (hb : peakTrial d β) (he : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ι),
      |window (inBox (l.L i) (α i)) (square (N i)) - magnetization p^2/4| < ε := by
  have hu : (Faint.half p)^2 < magnetization p^2/4 + ε := by unfold Faint.half; linarith
  have hl : ∀ᶠ i in (𝒰 : Filter ι), magnetization p^2/4 - ε < mass (avg l N i *ᵥ α i) := by
    rcases hp with hi|hi
    · exact view_lower ht hi hn h hb he
    exact bridge_lower ⟨ht,Or.inr hi⟩ hn h hb he
  filter_upwards [hl,hn.ceiling (trial_soft h) h.unit ht hu] with i hi hj
  rw [square_eq,← Pin.Net.wide_value]
  rw [abs_lt]
  unfold avg at hi hj
  constructor <;> linarith

end XY.Square.Drive
