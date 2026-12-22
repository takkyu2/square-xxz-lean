module

public import XXZ.AimOutput

/-!
# Selection of tilted maximizers followed by the reciprocal tilt limit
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

theorem choose_vectors (l : Road F p) {i j : Cell} (hf : Tendsto N F atTop)
    (hs : Tendsto T F (𝓝 0))
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in F, totalWeight (N a) * magnetization p - ε ≤
      funval i j (l.z a) (l.L a) (N a) 0) :
    ∃ α, Track l i j N T α := by
  have he (a) : ∃ u, mass u = 1 ∧ (Zone (l.z a).1 (l.z a).2.1 →
      funval i j (l.z a) (l.L a) (N a) (T a) =
        (pins i j (l.L a) (N a)).score (l.z a) (N a) (T a) u) := by
    by_cases h : Zone (l.z a).1 (l.z a).2.1
    · obtain ⟨u,hu,hs⟩ := value_at h (Nat.cast_nonneg (N a)) (pins i j (l.L a) (N a)) (T a)
      exact ⟨u,hu,fun _ => hs⟩
    exact ⟨vector (l.z a) (l.L a),(ground _ _).1,fun hz => (h hz).elim⟩
  choose α hu ho using he
  exact ⟨α,hf,hs,hh,Eventually.of_forall hu,l.zone.mono ho⟩

theorem separated (hf : Tendsto N F atTop) :
    Tendsto (fun a : ℕ × ι => (1+(a.1:ℝ)^2) * (6/(N a.2:ℝ))) (rounds F) (𝓝 0) := by
  refine Tendsto.curry (f:=fun (k : ℕ) a => (1+(k:ℝ)^2)*(6/(N a:ℝ))) ?_
  refine Eventually.of_forall fun k => ?_
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hf
  simpa using (hh.const_div_atTop (6:ℝ)).const_mul (1+(k:ℝ)^2)

theorem track_limit (l : Road F p) (ht : 0 < p.1) (hm : 0 < half p)
    (hf : Tendsto N F atTop)
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in F, totalWeight (N a) * magnetization p - ε ≤
      funval i j (l.z a) (l.L a) (N a) 0)
    (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ a in F, (k:ℝ)^2 * bill i j (l.z a) (l.L a) (N a) (invNat k) < ε := by
  obtain ⟨α,h⟩ := choose_vectors (i:=i) (j:=j) l.next (hf.comp (first F))
    (inv_small.comp (Faint.last F)) (fun δ hd => (first F).eventually (hh δ hd))
  have hv := h.output ht hm (h.soft (separated hf))
  suffices ∀ᶠ a in rounds F,
      (a.1:ℝ)^2 * bill i j (l.z a.2) (l.L a.2) (N a.2) (invNat a.1) < ε from
    eventually_curry_iff.mp this
  filter_upwards [hv.eventually (gt_mem_nhds he),h.unit,h.opt,l.next.zone,
    (Faint.last F).eventually (eventually_gt_atTop 0)] with a ha hu ho hz hk
  have hl := boost hz (Nat.cast_nonneg (N a.2)) (pins i j (l.L a.2) (N a.2)) hk hu
  refine lt_of_le_of_lt ?_ (show (pins i j (l.L a.2) (N a.2)).delta (amplify (α a) a.1) < ε from ha)
  unfold bill
  change funval i j (l.z a.2) (l.L a.2) (N a.2) (invNat a.1) = _ at ho
  rw [ho]
  exact hl

end XY.Square.Aim
