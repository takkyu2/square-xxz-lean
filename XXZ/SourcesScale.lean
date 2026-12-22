module

public import XXZ.SourcesPhase

/-!
# Viewing a single-site trial on a moving source scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sources

open Finset Matrix NormedSpace Response Tether Perron Pin Ray Disk Upper Ribbon Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {κ : Type} [Fintype κ] {L n : ℕ} {p q : Parameters} {i j : Site L}
  {t K μ s a c ε δ u r x y : ℝ} {z : ℂ} {A B F : Rop L} {v w : SwapTail.Test (Site L)}
  {H G : Op (Site L)} {σ τ : Config (Site L)}
  {P Q : κ → Site L} {X Y Z D : κ → ℝ}
variable {ι : Type} {U : Ultrafilter ι} {d : Regime U p}

/-- A single-site trial. The magnetization tolerance is independent of its excess scale. -/
def Polarized (p q : Parameters) (s ε : ℝ) (L : ℕ) :=
  ∃ v : Wave (Site L), mass v = 1 ∧ Faint.cost q v ≤ s^2 ∧
    magnetization p - ε ≤ 2*(ev v (ladder 0 false)).re

theorem Polarized.mono (h : Polarized p q s ε L) (hs : 0 ≤ s) (ha : s ≤ a) (he : ε ≤ δ) :
    Polarized p q a δ L := by
  obtain ⟨v,hv,hc,hm⟩ := h
  exact ⟨v,hv,hc.trans (pow_le_pow_left₀ hs ha 2),(sub_le_sub_left he _).trans hm⟩

theorem Polarized.of_hit (h : Pin.hit p q ε (fun _ : Fin 1 => (0:Site L)))
    (ha : ε ≤ s^2) (he : ε ≤ δ) : Polarized p q s δ L := by
  obtain ⟨v,hv,hc,hm⟩ := h
  exact ⟨v,hv,by rw [Faint.cost_eq,hv,mul_one]; exact hc.le.trans ha,
    (sub_le_sub_left he _).trans (hm 0).le⟩

def Prepared (d : Regime U p) := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (U : Filter ι),
  Polarized p (d.road.z i) (d.s i) ε (d.road.L i)

def scaled (d : Regime U p) (i : ι) :=
  (((d.s i)⁻¹:ℝ):ℂ) • Pin.gen (d.road.z i) (d.road.L i)

theorem base_scale (h : Pin.Base H) (hs : 0 < s) : Pin.Base (((s⁻¹:ℝ):ℂ) • H) := by
  refine ⟨herm_scaled h.herm _,ready_scale (by positivity) h.ready,?_⟩
  rw [peak_scaled h.herm (by positivity),h.flat,mul_zero]

theorem complete (d : Regime U p) : Whole U (scaled d) :=
  (d.road.zone.and d.pos).mono fun _ hi => base_scale (gen_base hi.1 _) hi.2

theorem scaled_rate (hz : Zone p.1 p.2.1) (hs : 0 < s) (hH : H.IsHermitian) (x : ℝ) :
    Pin.rate (((s⁻¹:ℝ):ℂ) • Pin.gen p L) H x = Pin.rate (Pin.gen p L) H (s*x) := by
  have he : (((s⁻¹:ℝ):ℂ) • Pin.gen p L) + (x:ℂ) • H =
      (((s⁻¹:ℝ):ℂ) • (Pin.gen p L + ((s*x:ℝ):ℂ) • H)) := by
    rw [smul_add,smul_smul,← Complex.ofReal_mul,inv_mul_cancel_left₀ hs.ne']
  rw [Pin.rate,Pin.rate,he,peak_scaled ((gen_base hz L).herm.add (herm_scaled hH _))
    (by positivity),div_mul_eq_div_div,inv_mul_eq_div]

end XY.Square.Sources
