module

public import XXZ.FlakeInit

/-!
# Uniform initialization by the local energy detector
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

variable {κ m e b δ : ℝ}

def Probe (t κ m ε δ : ℝ) (R : ℕ) :=
  ∀ K, Cusp.Band t κ δ K → ∀ᶠ L : ℕ in atTop,
    ∀ (ho : 2 ∣ L+3) (β : ℝ), 0 < β → 1 ≤ β * (δ*(K-2*t)*ε) →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Detected t K β ε (δ*(K-2*t)*ε) ho N R m

theorem Inputs.probes (p : Inputs t κ m e C γ ε) :
    ∀ᶠ R : ℕ in atTop, ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ Probe t κ m ε δ R := by
  filter_upwards [concentration p.base p.factor.eps] with R hr
  obtain ⟨δ,hd,hu,hk⟩ := hr
  refine ⟨δ,hd,hu,fun K ha => ?_⟩
  filter_upwards [hk K ha] with L hl
  intro ho β hb ht
  filter_upwards [hl ho β hb ht] with N hn
  intro _
  unfold Detected Alarm
  simpa only [Frost.Near,not_lt,abs_sub_comm (m^2) _,mul_assoc] using! hn

theorem Detected.weaken (p : Detected t K β ε H ho N R m)
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hh : b ≤ H) :
    Detected t K β ε b ho N R m := by
  have hv := volume_pos L
  exact Alarm.tighten p (fun v => cycle_nn ht hk (dtpos hb N).le v)
    (Crown.moment_pos ..).le (by norm_num) le_rfl (by gcongr)

end XY.Square.Sleet
