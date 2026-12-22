module

public import XXZ.BrookRamp

/-!
# Exponential integrability of the number of loops joining two sides
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {A : Mark L N → Prop} {T : Mark L N → Option Bool}
    {P : Fin N → Site L → ℝ}

theorem cross (ho : 2 ∣ L+3) (h : Ramp A T P δ a c)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < δ) :
    Yields A T ho a (rise P δ) (slope P) δ (fun u => 2*c*(marked u T).card) := by
  refine ⟨lift A T P h ha hd,slip A T P h,fun u => ?_⟩
  have hl (i : Fin N) : Dimer (rise P δ i) := by
    intro x hx
    simp only [rise,h.dimer i x hx,h.dimer (i+1) x hx]
  refine Shoal.reach ho u T hc P (barrier ho A T _ _ h.pair)
    (fun i => Pier.linear ho (hl i) _ _ _) ?_ ?_ (fun _ _ => rfl) ?_
  · intro i e he
    have hj := (onface (support A i) (joins T i) e).mp he
    apply sub_eq_zero.mpr
    by_contra hn
    obtain ⟨ha,hb⟩ := h.sync i e hn
    simp [joins,breaks,ha,hb] at hj
  · intro i x
    unfold rise; field_simp
  rintro ⟨i,x⟩ b hb
  obtain ⟨h₁,h₂⟩ := h.values i x b hb
  simp only [start,h₁,h₂,ite_self]

theorem crossings (h : Ramp A T P (dt N*β) a c)
    (hs : Sound ho (1/2) (1+d) β a N) (hd : 0 ≤ d) (hb : 0 < β)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Sleet.Cost (Crown.weight (1/2) (1+d) (dt N*β)) (Crown.moment (1/2) (1+d) 0 β L)
      (bill A T (dt N*β) a d) (fun u => 2*c*(marked u T).card) :=
  use_test hs hd hb (cross ho h ha hc (dtpos hb N))

end XY.Square.Brook
