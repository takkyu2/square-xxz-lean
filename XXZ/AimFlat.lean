module

public import XXZ.AimChoice

/-!
# Rigidity of the real support function after removing the pins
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
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}
variable {N K₁ : ι → ℕ} {T : ι → ℝ}

theorem inv_right : Tendsto invNat atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨inv_small,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact inv_pos.mpr (Nat.cast_pos.mpr hk)

theorem flat [F.NeBot] (l : Road F p) (ht : 0 < p.1) (hm : 0 < half p)
    (hf : Tendsto N F atTop)
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in F, totalWeight (N a) * magnetization p - ε ≤
      funval i j (l.z a) (l.L a) (N a) 0)
    {G : ℝ → ℝ} (hg : Ribbon.Lift Ribbon.band G)
    (hl : ∀ t, Tendsto (fun a => bill i j (l.z a) (l.L a) (N a) t) F (𝓝 (G t)))
    (t : ℝ) : G t = 0 := by
  have hz : G 0 = 0 := tendsto_nhds_unique (hl _) (by simp [bill])
  have hp (x) : 0 ≤ G x := ge_of_tendsto (hl x) (l.zone.mono fun _ hq => (bill_mem hq _ _ _ _ _).1)
  apply le_antisymm _ (hp t)
  by_contra! hh'
  obtain ⟨c,hc,hc'⟩ := Ribbon.gain hg (by simpa [hz] using hp)
    (show G 0 < G t by rwa [hz])
  obtain ⟨k,hk,ha,hb⟩ := ((eventually_gt_atTop 0).and
    ((inv_right.eventually hc').and (track_limit l ht hm hf hh (half_pos hc)))).exists
  have hu := le_of_tendsto ((hl (invNat k)).const_mul ((k:ℝ)^2)) (hb.mono fun _ h => h.le)
  rw [hz,sub_zero] at ha
  have h₁ := mul_le_mul_of_nonneg_left ha (sq_nonneg (k:ℝ))
  have he : (k:ℝ)^2 * (c*(invNat k)^2) = c := by
    unfold invNat
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
  exact (half_lt_self hc).not_ge (he.ge.trans (h₁.trans hu))

theorem vanish [F.NeBot] (l : Road F p) (ht : 0 < p.1) (hm : 0 < half p)
    (ha : Agree p.1 p.2.1 p.2.2) (i j : Cell) :
    ∃ U : Ultrafilter (ℕ × ι), (U : Filter (ℕ × ι)) ≤ rounds F ∧
      ∀ t, Tendsto (fun a : ℕ × ι => bill i j (l.z a.2) (l.L a.2) a.1 t) U (𝓝 0) := by
  obtain ⟨U,g,hu,hg,hl⟩ := support l i j
  let m := l.pulled ((first F).mono_left hu)
  refine ⟨U,hu,fun t => ?_⟩
  have he := flat (i:=i) (j:=j) m ht hm ((Faint.last F).mono_left hu)
    (fun _ h => (zero_high l ht ha i j h).filter_mono hu) hg hl t
  rw [← he]
  exact hl _

end XY.Square.Aim
