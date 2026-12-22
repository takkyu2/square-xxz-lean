module

public import XXZ.TetherSmall
public import XXZ.FaintUniform

/-!
# Local comparison in a moving frame
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}
variable {ι : Type} {f : Filter ι} {P : Parameters} {d : Faint.Road f P}
  {α β : ∀ i, SwapTail.Test (Site (d.L i))} {g : ι → ℝ} {u₁ : Faint.Pts d}

def shiftSite (i : Site L) (v : Cell) := i + project L v

theorem shifted_pair (l r : SwapTail.Test (Site L)) (i : Site L) (v w : Cell) :
    (corr (inBox L (translate L (-i) (state l r))) v w).re =
      avg (root l r) (root l r) (pair (shiftSite i v) (shiftSite i w)) := by
  have hh := move_pair (Equiv.addLeft (-i)) (state l r) (shiftSite i v) (shiftSite i w)
  have he (v : Cell) : Equiv.addLeft (-i) (shiftSite i v) = project L v := neg_add_cancel_left _ _
  rw [he,he] at hh
  change XY.pair (pureMoments (move (Equiv.addLeft (-i)) (state l r))) (project L v) (project L w) = _
  rw [hh]
  unfold XY.pair pureMoments
  rw [hop_word,← embed_pair,state,ev_lift,Complex.ofReal_re]

theorem pair_approx (ht : 0 < P.1) (hs : Tendsto g f (𝓝 0)) (hc : ∀ᶠ i in f,
    Data (d.z i) (g i) C (α i) (β i)) (u : Faint.Pts d) (v w : Cell) (he : 0 < ε) :
    ∀ᶠ i in f, avg (α i) (β i) (pair (shiftSite (u i) v) (shiftSite (u i) w)) -
      (corr (inBox (d.L i) (translate (d.L i) (-(u i)) (state (α i) (β i)))) v w).re ≤ ε := by
  have hh : Tendsto (fun i => Near.magnitude (d.z i).1 (d.z i).2.1 (d.z i).2.2)
      f (𝓝 (Near.magnitude P.1 P.2.1 P.2.2)) :=
    (show Continuous (fun p : Parameters => Near.magnitude p.1 p.2.1 p.2.2) by
      unfold Near.magnitude; fun_prop).continuousAt.tendsto.comp d.close
  obtain ⟨δ,hδ,h⟩ := pair_threshold C (SwapTail.count (w-v))
    (Near.magnitude P.1 P.2.1 P.2.2 + 1) (half_pos ht) he
  filter_upwards [hs.eventually (ge_mem_nhds hδ),hc,
    d.close.fst_nhds.eventually (le_mem_nhds (half_lt_self ht)),
    hh.eventually (ge_mem_nhds (lt_add_one _))] with i hi hci hti hai
  rw [shifted_pair]
  exact h hti hai hi hci ⟨w-v,le_rfl,by simp [shiftSite,add_assoc,← project_add]⟩

end XY.Square.Tether
