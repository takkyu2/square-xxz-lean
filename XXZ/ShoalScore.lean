module

public import XXZ.ShoalFilm

/-!
# The measured flux in terms of the single film on vertical strands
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

variable (ho : 2 ∣ L+3) {d : Gate L} {l : Letter L}
    {h : Edge L → ℝ} {q : Site L → ℝ}

def passage (h : Edge L → ℝ) (l : Letter L) (σ τ : Config (Site L)) : ℝ :=
  match l with
  | some (e,true) => h e * (Canal.current ho σ e.1 - Canal.current ho τ e.1)
  | _ => 0

theorem observed (hl : Linear d ho q h) (hz : ∀ e, (e,true) ∈ d.cut → h e = 0) :
    work d ho δ l σ (after l σ τ) = δ * Canal.dot ho q σ + passage ho h l σ τ := by
  rw [work,hl.1]
  congr 1
  cases l with
  | none => rfl
  | some m =>
    rcases m with ⟨e,_|_⟩
    · rw [after_straight _ (by simp [Turn]) σ τ]
      simp [Canal.amount,passage]
    rw [Canal.amount,passage]
    split
    · rw [hz _ ‹_›,zero_mul]
    rw [hl.2,hl.2,current_same ho (after_turn (e:=e) (σ:=σ) (τ:=τ) (.inl rfl)),mul_sub]

def score (Q : Fin N → Site L → ℝ) (H : Fin N → Edge L → ℝ)
    (δ : ℝ) (u : Story L N) (v : Film L N) :=
  ∑ i, (δ * Canal.dot ho (Q i) (v i) + passage ho (H i) (u i) (v i) (v (i+1)))

theorem scored (hl : ∀ i, Linear (D i) ho (Q i) (H i))
    (hz : ∀ i e, (e,true) ∈ (D i).cut → H i e = 0)
    (hb : Balanced ho D δ u) (v : Film L N)
    (hv : ∀ i, Loose (D i) (u i) (v i) (v (i+1)))
    (ha : a ≤ score ho Q H δ u v) : Realized ho D δ u a := by
  refine realize ho D hb (w:=fun i => after (u i) (v i) (v (i+1)))
    (v:=v) (fun i => after_ok _ _ (hv i)) (ha.trans_eq ?_)
  exact sum_congr rfl fun i _ => (observed ho (hl i) (hz i)).symm

end XY.Square.Shoal
