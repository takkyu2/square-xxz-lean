module

public import XXZ.TileCost

/-!
# Bridges of unit steps and the corresponding hard-square stripes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Stripe

open Blocks Finset

abbrev W (m : ℕ) := 2*(2*m)+3
abbrev H (m : ℕ) := 2*m
abbrev Panel (m : ℕ) := Blocks.Tile (W m) (H m)

variable {m : ℕ}
def legal (p : Fin m → ℕ) := StrictMono p ∧ ∀ i, 1 ≤ p i ∧ p i ≤ H m
abbrev Bridge (m : ℕ) := {p : Fin m → ℕ // legal p}

instance bridgeFinite : Fintype (Bridge m) := by
  let f (p : Bridge m) (i : Fin m) : Fin (H m+1) := ⟨p.val i,Nat.lt_succ_of_le (p.property.2 i).2⟩
  apply Fintype.ofInjective f
  intro p q h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

def visits (p : Fin m → ℕ) (y : ℕ) := ∑ i, if p i ≤ y then 1 else 0

theorem visits_le (p : Fin m → ℕ) (y : ℕ) : visits p y ≤ m := by
  rw [visits,sum_boole,Nat.cast_id]
  exact (card_filter_le _ _).trans (by simp)

theorem visits_step (p : Bridge m) (y : ℕ) : visits p.val (y+1) = visits p.val y +
    if y+1 ∈ Set.range p.val then 1 else 0 := by
  have he (i) : (if p.val i ≤ y+1 then 1 else 0 : ℕ) = (if p.val i ≤ y then 1 else 0) +
      (if p.val i = y+1 then 1 else 0) := by split_ifs <;> omega
  simp only [visits,he,sum_add_distrib]
  congr 1
  split
  · rename_i hy
    obtain ⟨j,hj⟩ := hy
    simp [← hj,p.property.1.injective.eq_iff]
  rename_i hy
  apply sum_eq_zero
  intro i _
  exact ite_eq_right (fun e => hy ⟨i,e⟩)

def height (p : Fin m → ℕ) (y : ℕ) := H m - y + 2*visits p y

theorem height_bound (p : Fin m → ℕ) (y : ℕ) : height p y + 2 < W m := by
  unfold height H W
  have := visits_le p y
  omega

theorem height_closed (p : Bridge m) :
    height p.val 0 = H m ∧ height p.val (H m) = H m := by
  have h₁ : visits p.val 0 = 0 := sum_eq_zero fun i _ =>
    ite_eq_right (not_le.mpr (p.property.2 i).1)
  have h₂ : visits p.val (H m) = m := by
    unfold visits
    simp [fun i => (p.property.2 i).2]
  simp [height,h₁,h₂,H]

theorem height_step (p : Bridge m) (y : ℕ) (hy : y < H m) :
    height p.val y + 1 = height p.val (y+1) ∨ height p.val (y+1) + 1 = height p.val y := by
  unfold height
  rw [visits_step]
  split <;> omega

def bit (s x : ℕ) := decide ((x ≤ s ∧ (x+s)%2=1) ∨ (s < x ∧ (x+s)%2=0))
def drawing (p : Bridge m) (r : Panel m) := bit (height p.val r.2.val) r.1.val

theorem bit_near (x s : ℕ) :
    (bit s x = false ∧ bit s (x+1) = false) ↔ x=s := by
  simp only [bit,decide_eq_false_iff_not]
  omega

theorem bit_other (x s : ℕ) : bit s x = true → bit s (x+1) = false := by
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem bit_next (x s t : ℕ) (h : s+1=t ∨ t+1=s) :
    bit s x = true → bit t x = false := by
  simp only [bit,decide_eq_true_eq,decide_eq_false_iff_not]
  omega

theorem drawing_injective : Function.Injective (drawing (m := m)) := by
  intro p q e
  have he (y : ℕ) (hy : y ≤ H m) : height p.val y = height q.val y := by
    rcases hy.eq_or_lt with he|hy
    · rw [he,(height_closed p).2,(height_closed q).2]
    have h (x : ℕ) (hx : x < W m) := congrFun e (⟨x,hx⟩,⟨y,hy⟩)
    dsimp [drawing] at h
    let s := height p.val y
    have hs : s+2 < W m := height_bound _ _
    apply (bit_near _ _).mp
    rw [← h s (by omega),← h (s+1) (by omega)]
    exact (bit_near _ _).mpr rfl
  apply Subtype.ext
  apply p.property.1.eq_of_range_eq q.property.1
  ext a
  by_cases ha : 1 ≤ a ∧ a ≤ H m
  · obtain _|y := a
    · omega
    have h₁ := he (y+1) ha.2
    have h₂ := he y (by omega)
    simp only [height,visits_step] at h₁ h₂
    split_ifs at h₁ <;> first | tauto | omega
  exact iff_of_false (fun ⟨i,hi⟩ => ha (hi ▸ p.property.2 i))
    (fun ⟨i,hi⟩ => ha (hi ▸ q.property.2 i))

end XY.Square.Stripe
