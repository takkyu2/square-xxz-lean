module

public import XXZ.CanalGradient

/-!
# Conservation of the change in horizontal flux
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)
variable {d : Gate L} {l : Letter L} {a b c : Config (Site L)}

theorem conserved {B : Site L → ℝ} {H : Edge L → ℝ} {Q : Site L → ℝ}
    (hl : Linear d ho Q H) (hg : Gradient d H B)
    (h : fits d l σ τ c) (hv : Paired l a b)
    (hs : ∀ m, l = some m → m ∈ d.cut → ∀ x, incident m.1 x →
      a x = false ∧ b x = false) :
    amount d l (dye ho (combine σ a)) (dye ho (combine τ b)) -
      amount d l (dye ho σ) (dye ho τ) =
      (dot ho B (combine σ a) - dot ho B σ) - (dot ho B (combine τ b) - dot ho B τ) := by
  by_cases hn : ∀ m, l = some m → m ∉ d.cut
  · have hh : Paired l σ τ := by
      cases l with
      | none => exact h.2
      | some m => simpa only [hn m rfl,ite_false] using h.2
    rw [flux_uncut ho hl hg (combine_paired hh hv) hn,flux_uncut ho hl hg hh hn]
    ring
  push Not at hn
  obtain ⟨m,rfl,hm⟩ := hn
  have hq : Quiet m.1 σ τ := by simpa only [hm,ite_true] using h.2
  rw [amount,amount,ite_eq_left hm,ite_eq_left hm,sub_self,eq_comm,sub_eq_zero,
    dot,dot,dot,dot,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : incident m.1 x
  · obtain ⟨ha,hb⟩ := hs _ rfl hm _ hi
    simp [current,combine,ha,hb]
  simp only [current,combine,hq _ hi,paired_quiet hv x hi]

end XY.Square.Canal
