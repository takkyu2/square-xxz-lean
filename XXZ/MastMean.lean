module

public import XXZ.MastHits

/-!
# Averaging over the 27 neighboring translations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

def listSum (M : Board L N) (A : Finset M.r.Blocks) (b : Dawn.Box) (u : Story L N) :=
  ∑ i : A, (Sun.count M.r (i.val + Dawn.delta M.r b) u:ℝ)

theorem sum_cost (hf : Dawn.free M.r A) (b : Dawn.Box) :
    Sleet.Cost M.weight M.norm (A.card*(rate*(M.R:ℝ)^3)) (listSum M A b) := by
  let d := Dawn.delta M.r b
  have hs : Dawn.Separate M.r (fun i : A => i.val + d) := by
    intro i j hn h
    obtain ⟨k,hi,hj⟩ := h
    exact hf i i.property j j.property (fun h => hn (Subtype.ext h))
      ⟨k+ -d,by simpa using translate hi (-d),by simpa using translate hj (-d)⟩
  have he := Mast.events M M.scale hs
  rw [Fintype.card_coe] at he
  exact he

theorem mean_cost (hf : Dawn.free M.r A) (hr : 1 ≤ (M.R:ℝ)) :
    Sleet.Cost M.weight M.norm (rate*A.card)
      (fun u => (uniform fun b => listSum M A b u)/M.R^3) := by
  refine Port.thin M.hw M.total (Sleet.blend M.hw (sum_cost hf)) (a:=(1:ℝ)/M.R^3)
    (by positivity) (div_le_one_of_le₀ (one_le_pow₀ hr) (by positivity)) ?_ ?_
  · intro u
    exact le_of_eq (by ring)
  have he : 0 < (M.R:ℝ) := by linarith
  exact le_of_eq (by field_simp)

end XY.Square.Mast
