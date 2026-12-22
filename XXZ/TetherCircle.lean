module

public import XXZ.TetherOffsets

/-!
# Mixed transverse amplitudes obey the same radius as soft states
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

def Linked (l r : SwapTail.Test (Site L)) := ∀ i j : Site L,
  avg l r (atom i true) * avg l r (atom j false) ≤ avg l r (pair i j)

theorem window_floor (ω : State) (S : Finset Cell) (hs : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∈ S, a ≤ (corr ω i j).re) : a ≤ window ω S := by
  have hp : 0 < (S.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [window,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _i ∈ S, ∑ _j ∈ S, a := by simp [sq]; ring
    _ ≤ _ := sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj

theorem linked_radius [f.NeBot] (ht : 0 < P.1) (hs : Tendsto g f (𝓝 0)) (hc : ∀ᶠ i in f,
    Data (d.z i) (g i) C (α i) (β i)) (hl : ∀ᶠ i in f, Linked (α i) (β i))
    (u : Faint.Pts d)
    (ha : ∀ v, Tendsto (fun i => avg (α i) (β i) (atom (shiftSite (u i) v) true)) f (𝓝 a))
    (hb : ∀ v, Tendsto (fun i => avg (α i) (β i) (atom (shiftSite (u i) v) false)) f (𝓝 b)) :
    a*b ≤ magnetization P ^ 2 / 4 := by
  by_contra! he
  obtain ⟨y,hy,hy'⟩ := exists_between he
  obtain ⟨s,N,hs',h⟩ := Faint.uniform_ceiling ht hy
  let ε := (a*b-y)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hy')
  let S := square N
  let ω i := inBox (d.L i) (translate (d.L i) (-(u i)) (state (α i) (β i)))
  have hu : ∀ᶠ i in f, ∀ v ∈ S, ∀ w ∈ S, y ≤ (corr (ω i) v w).re := by
    apply S.finite_toSet.eventually_all.mpr
    intro v _
    apply S.finite_toSet.eventually_all.mpr
    intro w _
    have hy'' : y+ε < a*b := by unfold ε; linarith
    filter_upwards [pair_approx ht hs hc u v w hε,hl,
      ((ha v).mul (hb w)).eventually (le_mem_nhds hy'')] with i hi hli hii
    have h₁ := (show y+ε ≤ _ from hii).trans (hli _ _)
    unfold ω
    linarith only [hi,h₁]
  obtain ⟨i,hi,hz,hf,hg,hc',hd⟩ := (hu.and (d.zone.and ((d.far.eventually (eventually_ge_atTop N)).and
    ((hs.eventually (gt_mem_nhds hs')).and (hc.and (d.close.eventually (Metric.ball_mem_nhds _ hs'))))))).exists
  obtain ⟨hm,hq⟩ := hc'.soft hz.pos
  have hn : S.Nonempty := by rw [show S = _ from square_eq N]; exact univ_nonempty.map
  refine (h (d.z i) hd hz.pos hz.bound _ N le_rfl hf _ ?_ ?_).not_ge (window_floor _ _ hn hi)
  · rw [translate,move_mass,hm]
  rw [translate_energy]
  exact hq.trans_lt hg

end XY.Square.Tether
