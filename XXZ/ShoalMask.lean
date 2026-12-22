module

public import XXZ.ShoalBand

/-!
# Realizing the charge on any subfamily of turn loops
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (u : Story L N) {v : Film L N}

theorem loose_mask (ho : 2 ∣ L+3) (h : Band D Q)
    (hv : Crown.Valid (Region.turns u) v) (i : Fin N) :
    Loose (D i) (u i) (masked Q v i) (masked Q v (i+1)) := by
  constructor
  · intro x hx he
    simp only [masked,h.time i x he,straight_film u ho hv hx]
  rintro ⟨e,_|_⟩ hi he
  · obtain ⟨ha,hb⟩ := h.seam _ _ he
    simp [masked,ha,hb]
  have hh : Paired (some (e,true)) (v i) (v (i+1)) := by
    simpa only [Region.turns,Function.comp_apply,hi,Region.plain,Option.bind_some,ite_true]
      using hv i
  obtain ⟨ha,hb⟩ := h.turn _ _ he
  simp only [masked,ha,hb,hh.1,hh.2.1,implies_true,and_self]

theorem score_mask :
    score ho Q 0 δ u (masked Q v) = ∑ i, δ * Canal.dot ho (Q i) (v i) := by
  have hs (i : Fin N) : passage ho (0 : Edge L → ℝ) (u i) (masked Q v i)
      (masked Q v (i+1)) = 0 := by unfold passage; split <;> simp
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply,hs,add_zero]
  apply congrArg (δ * ·)
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : Q i x = 0
  · simp [hx]
  simp [masked,Canal.current,hx]

theorem take_charge (h : Band D Q) (hl : ∀ i, Linear (D i) ho (Q i) 0)
    (hv : Crown.Valid (Region.turns u) v) :
    Realized ho D δ u (∑ i, δ * Canal.dot ho (Q i) (v i)) :=
  scored ho (H:=0) hl (fun _ _ _ => rfl) (band_balance ho u h hl)
    (masked Q v) (loose_mask u ho h hv) (score_mask ho u).symm.le

end XY.Square.Shoal
