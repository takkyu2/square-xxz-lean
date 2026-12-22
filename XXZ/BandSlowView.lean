module

public import XXZ.BandView

/-!
# Slow observation windows automatically resolve all fixed displacements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

theorem slow (d : Clock l) (ht : 0 < p.1) (hp : Suitable p) :
    ∃ N, View d N := by
  let a i := √(d.s i)
  let b n := 1 / ((n:ℕ)+1:ℝ)
  have ha (i) : 0 < a i := Real.sqrt_pos.mpr (d.pos i)
  have hb (n) : 0 < b n := by unfold b; positivity
  have he : Tendsto a F (𝓝 0) := by simpa [a] using d.zero.sqrt
  obtain ⟨N,hn,hL,hu⟩ := diagonalize (J:=fun i n =>
    coherent (l.z i) (l.L i) n (a i) (b n)) l.far (fun n => fixed l ht hp he n (hb n))
  refine ⟨N,view ⟨hn,Eventually.of_forall hL⟩ d ha (fun i => (hb (N i)).le) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hn) hu⟩
  exact he.congr fun i => by
    rw [eq_div_iff (ha i).ne',← sq,show a i=√(d.s i) from rfl,Real.sq_sqrt (d.pos i).le]

theorem View.track (hn : View d N) (h : Flat d α) :
    Tendsto (fun i => Pulse.val (α i) (Band.ay (avg l N i)) - Pulse.val (α i) (W 0)) F (𝓝 0) := by
  have hw := h.still.form (A₁:=fun i => W 0) h.small (D:=1)
    (Eventually.of_forall fun i => w_le _)
  have ha := h.still.form (A₁:=fun i => Band.ay (avg l N i)) h.small (D:=2*1)
    (Eventually.of_forall fun _ => ay_norm (wide_norm ..))
  have he := ((hn.ay _ (stop_rate d h.small)).sub ha).add hw
  simp only [sub_zero,add_zero] at he
  refine he.congr fun i => ?_
  simp only [Pulse.val]
  ring

end XY.Square.Band
