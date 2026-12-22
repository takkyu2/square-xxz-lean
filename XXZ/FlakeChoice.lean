module

public import XXZ.FlakeProbe

/-!
# Choice of a strictly positive common exponent for all large boxes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {κ m e b δ : ℝ} {l : ℕ}

structure Setup (t κ m e b δ : ℝ) (R : ℕ) : Prop where
  pos : 0 < b
  band : 0 < δ
  cap : δ ≤ 1
  data : ∃ C γ ε, Inputs t κ m e C γ ε ∧ Probe t κ m ε δ R ∧
    Chain γ ε b R ∧ b ≤ δ*ε

theorem choice (p : Cusp.Base t κ m) (he : 0 < e) :
    ∀ᶠ R : ℕ in atTop, ∃ b δ, Setup t κ m e b δ R := by
  obtain ⟨C,γ,ε,h⟩ := inputs p he
  have hg := h.factor.pos
  have hu := h.factor.eps
  have ha := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (4/(γ*ε^2)))
  filter_upwards [h.probes,ha] with R hr hR
  obtain ⟨δ,hd,hcap,hp⟩ := hr
  let b := min (δ*ε) (γ*ε^2/4)
  refine ⟨b,δ,by unfold b; positivity,hd,hcap,C,γ,ε,h,hp,⟨hg,hu,?_,?_⟩,min_le_left ..⟩
  · rw [mul_comm,← div_le_iff₀ (by positivity)]
    exact hR.trans (by gcongr; omega)
  rw [mul_comm,← le_div_iff₀ (by norm_num)]
  exact min_le_right ..

theorem rate_probe (hd : 0 < δ) (he : 0 < ε) (hp : b ≤ δ*ε) {B : ℕ} [NeZero B]
    (hx : 1 ≤ (K-2*t)*(B:ℝ)^2) : rate b B ≤ δ*(K-2*t)*ε := by
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  rw [rate,div_le_iff₀ (by positivity)]
  linear_combination hp + δ*ε*hx

end XY.Square.Sleet
