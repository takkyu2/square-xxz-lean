module

public import XXZ.ShoreGuard

/-!
# Equality of clipped and original winding charge
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {P : p.Blocks → Component u} {θ : Brook.Loop u → Component u}
  {φ : Component u → Bool}

theorem Binding.charge_eq (h : Binding ho r D u G θ) (φ : Component u → Bool) :
    particle (dye ho (color u φ 0)) =
      particle (dye ho (color (Region.turns u) (φ ∘ θ) 0)) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  change 2 * particle (paint ho (color (Region.turns u) (φ ∘ Region.parent u)) 0) =
      2 * particle (paint ho (color (Region.turns u) (φ ∘ θ)) 0)
  rw [sign_expand,sign_expand]
  apply congrArg Int.cast
  refine sum_congr rfl fun l _ => ?_
  by_cases hw : winding ho (Region.turns u) l 0 = 0
  · simp [hw]
  simp only [Function.comp_apply,h.fixed l hw]

theorem Ground.clipped (hG : Ground s a D u G P) (h : Binding ho r D u G θ)
    (he : Even r.x.width) (φ : Component u → Bool) :
    ∑ i ∈ bulk r (buffered r D),
      parcel ho r (color (Region.turns u) (φ ∘ θ)) i =
      N * (2*particle (dye ho (color u φ 0))) := by
  have hh : Prescribed r (Dike.around r D) u G φ (color (Region.turns u) (φ ∘ θ)) :=
    fun i x hx => congrArg φ (h.own (loopAt u (i,x)) _ ⟨hx,(i,x),rfl,rfl⟩)
  rw [h.charge_eq φ]
  have hn {i} (hi : i ∉ buffered r D) : i ∉ Region.pad r (Dike.around r D) :=
    fun h' => hi (pad_sub _ _ h')
  refine bulk_total (valid_color _ _) ?_ ?_ he
  · exact fun i x y hx => hh.constant i x y (hn hx)
  exact fun i x hx => hh.static hG.outer i x (hn hx)

end XY.Square.Shore
