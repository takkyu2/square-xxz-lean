module

public import XXZ.BandsRayPos

/-!
# Removing the six reflected channels from the lower-bound problem
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Rays

open Finset Factor Ledger Dots

variable {L n m i j u v : ℕ} {t K a b : ℝ} {ψ : Wave (Site L)} {F : Harmonics} {k : Slot}

def Backs (C V : Chart) :=
  ∀ k : Slot, (∀ i j, V k i j = C k i j) ∨ ∃ A B, compare C V k A B

theorem Backs.channel_le {C V : Chart} (hb : Backs C V)
    (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1) (k : Slot) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      program V k (spatial hg a (channel k)) ≤ program C k (spatial hg a (channel k)) := by
  rcases hb k with h|⟨A,B,h⟩
  · have he : program V k = program C k := by ext F; simp [program,h]
    filter_upwards with L _ ψ hg
    rw [he]
  filter_upwards [positive ht hk ha k A B] with L hp hl ψ hg
  have hh := compares h (spatial_sym hl ht hg (channel_regular k) a)
  apply le_of_mul_le_mul_left _ unit_pos
  exact (le_add_of_nonneg_right (hp hl hg)).trans_eq hh

theorem Backs.price_le {C V : Chart} (hb : Backs C V)
    (ht : 0 < t) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ {ψ : Wave (Site L)} (hg : Ground t K (2*K) L ψ),
      Bands.total (program V) hg a ≤ Bands.total (program C) hg a := by
  filter_upwards [eventually_all.mpr (hb.channel_le ht hk ha)] with L h hl ψ hg
  exact sum_le_sum fun k _ => h k hl hg

def base (C : Chart) (D E : Rows) : Chart := fun k i j =>
  if k = 0 then C 0 i j else if k = 1 then source D 0 i j else
  if k = 2 then source E 0 i j else 0

theorem base_strength (C : Chart) (D E : Rows) :
    strength (program (base C D E)) = strength (program C) := by
  rw [strength_eq,strength_eq]
  rfl

theorem Backs.yields {C : Chart} {D E : Rows} {Q : Bill}
    (hb : Backs C (base C D E)) (hk : 0 < K) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (h : Yields K a b (program (base C D E)) Q) :
    Yields K a b (program C) Q := by
  intro ε hε
  filter_upwards [h ε hε,hb.price_le (by norm_num : (0:ℝ) < 1/2) hk ha] with L h₁ h₂ hl ψ hg
  rw [← base_strength C D E]
  exact (h₁ hl hg).trans (h₂ hl hg)

end XY.Square.Bands.Rays
