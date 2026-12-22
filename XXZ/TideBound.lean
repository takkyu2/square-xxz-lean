module

public import XXZ.TideWide

/-!
# Arithmetic for intermediate radii and lifted displacement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {v w : V} {i j : ℕ}

theorem norm_nonneg (n B : ℕ) (d : Ice.Dir) : 0 ≤ normBound n B d := by
  unfold normBound; positivity

theorem norm_pos (hn : 0 < n) (hb : 0 < B) (d : Ice.Dir) : 0 < normBound n B d := by
  cases d <;> simp [normBound,rate,hn,hb]

theorem norm_mono (h : R ≤ B) (n : ℕ) (d : Ice.Dir) :
    normBound n R d ≤ normBound n B d := by unfold normBound; gcongr

theorem norm_add (n B R : ℕ) (d : Ice.Dir) :
    normBound n (B+R) d = normBound n B d + normBound n R d := by
  simp [normBound,mul_add]

theorem box.mono (h : box n B v) (hh : B ≤ R) : box n R v :=
  fun d => (h d).trans (norm_mono hh ..)

theorem box.sub (h : box n B v) (hh : box n B w) : box n (2*B) (v-w) := by
  intro d
  rw [Pi.sub_apply,two_mul,norm_add]
  exact (abs_sub ..).trans (add_le_add (h d) (hh d))

theorem hits.mono (h : hits n B v) (hh : R ≤ B) : hits n R v := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,(norm_mono hh _ _).trans hd⟩

theorem reaches_between (h : box n R v) (ht : hits n (R+B) w) : hits n B (w-v) := by
  obtain ⟨d,hd⟩ := ht
  rw [norm_add] at hd
  refine ⟨d,?_⟩
  rw [Pi.sub_apply]
  linarith [h d,abs_sub_abs_le_abs_sub (w d) (v d)]

end XY.Square.Tide
