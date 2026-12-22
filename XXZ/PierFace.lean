module

public import XXZ.PierCharge

/-!
# Separating the cost of suppressed diagonal bonds from face crossings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pier

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk NormedSpace Matrix
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable {d : ℝ}

def cuts (S B : Finset (Edge L)) : Finset (Record L) :=
  (S ×ˢ {false}) ∪ (B ×ˢ {true})

theorem off (S B : Finset (Edge L)) (e : Edge L) :
    (e,false) ∈ cuts S B ↔ e ∈ S := by simp [cuts]

theorem onface (S B : Finset (Edge L)) (e : Edge L) :
    (e,true) ∈ cuts S B ↔ e ∈ B := by simp [cuts]

theorem cut_rates (S B : Finset (Edge L)) (d : ℝ) :
    ∑ m ∈ cuts S B, Crown.rate (1/2) (1+d) m =
      S.card * (d/2) + B.card * (1/2) := by
  have he : Disjoint (S ×ˢ ({false} : Finset Bool)) (B ×ˢ ({true} : Finset Bool)) := by
    rw [Finset.disjoint_left]
    simp
  rw [cuts,sum_union he,sum_product,sum_product]
  simp [Crown.rate]
  ring

theorem charge (S B : Finset (Edge L)) (d a : ℝ) :
    fee (1/2) (1+d) a S (cuts S B) = (6*a^2 + 8*d) * S.card + 8*B.card := by
  rw [fee,cut_rates]
  ring

def design (ho : 2 ∣ L+3) (S B : Finset (Edge L)) (U : Finset (Site L))
    (q : Site L → ℝ) (h : Edge L → ℝ) :=
  gate ho q h (cuts S B) U

theorem paid (ho : 2 ∣ L+3) {S : Finset (Edge L)} (B : Finset (Edge L))
    (U : Finset (Site L)) {q : Site L → ℝ} {h : Edge L → ℝ}
    (hb : RangeOn S a (bonds q)) (hh : RangeOn S a h) :
    Allowed ho a S (design ho S B U q h) := ⟨_,_,hb,hh,rfl⟩

end XY.Square.Pier
