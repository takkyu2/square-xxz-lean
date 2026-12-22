module

public import XXZ.Bits
public import XXZ.Star

/-!
# Occupancy codes, edges and translates of the finite test window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset Diag

abbrev I := Fin 30
abbrev Edge := ℕ × ℕ
abbrev atI (i : ℕ) : I := Fin.ofNat _ i
abbrev P (i : ℕ) := (520093662:ℕ).testBit i = true
abbrev H (i : ℕ) := (243136462:ℕ).testBit i = true
abbrev V (i : ℕ) := (8126430:ℕ).testBit i = true

abbrev steps (x y i j : ℕ) :=
  (x.testBit i = true ∧ j = i + 1) ∨ (y.testBit i = true ∧ j = i + 6)
abbrev near := steps 243136462 8126430
abbrev active := steps 70906756 3270540
def frame : Finset Edge := (range 30 ×ˢ range 30).filter fun e => near e.1 e.2
def edges : Finset Edge := (range 30 ×ˢ range 30).filter fun e => active e.1 e.2

theorem small {x i : ℕ} (hx : x < 2^30) (h : x.testBit i) : i < 30 :=
  (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp ((Nat.ge_two_pow_of_testBit h).trans_lt hx)

theorem smallP {i} (hp : P i) : i < 30 := small (by decide) hp

theorem near_props {i j : ℕ} (h : near i j) :
    P i ∧ P j ∧ i < j ∧ (j=i+1 → i%6<5) := by
  have h0 : i < 30 := h.elim (fun hh => small (by decide) hh.1)
    (fun hv => small (by decide) hv.1)
  have hh : ∀ k : I, H k → P k ∧ P (k.val+1) ∧ k.val%6 < 5 := by decide +kernel
  have hv : ∀ k : I, V k → P k ∧ P (k.val+6) := by decide +kernel
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · obtain ⟨a,b,c⟩ := hh ⟨i,h0⟩ h
    exact ⟨a,b,by omega,fun _ => c⟩
  · obtain ⟨a,b⟩ := hv ⟨i,h0⟩ h
    exact ⟨a,b,by omega,by omega⟩

theorem is_near {i j : ℕ} (h : active i j) : near i j := by
  have hh : ∀ k : I, (70906756:ℕ).testBit k → H k := by decide +kernel
  have hv : ∀ k : I, (3270540:ℕ).testBit k → V k := by decide +kernel
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inl ⟨hh ⟨i,small (by decide) h⟩ h,rfl⟩
  · exact .inr ⟨hv ⟨i,small (by decide) h⟩ h,rfl⟩

@[simp] theorem frame_iff {e : Edge} : e ∈ frame ↔ near e.1 e.2 := by
  simp only [frame,mem_filter,mem_product,mem_range,and_iff_right_iff_imp]
  intro h
  have hp := near_props h
  exact ⟨smallP hp.1,smallP hp.2.1⟩

@[simp] theorem edges_iff {e : Edge} : e ∈ edges ↔ active e.1 e.2 := by
  simp only [edges,mem_filter,mem_product,mem_range,and_iff_right_iff_imp]
  intro h
  have hp := near_props (is_near h)
  exact ⟨smallP hp.1,smallP hp.2.1⟩

theorem edge_count : edges.card = 25 := by decide +kernel
theorem frame_count : frame.card = 41 := by decide +kernel

theorem atI_val {i : ℕ} (h : i < 30) : (atI i).val = i :=
  Nat.mod_eq_of_lt h

theorem distinct {i j : ℕ} (h : near i j) : atI i ≠ atI j := by
  obtain ⟨a,b,c,_⟩ := near_props h
  intro he
  exact c.ne (by simpa only [atI_val (smallP a), atI_val (smallP b)] using congrArg Fin.val he)

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack f n ||| (if f n then 2^n else 0)

theorem pack_bit (f : ℕ → Bool) (n i : ℕ) :
    (pack f n).testBit i = (decide (i < n) && f i) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,Nat.testBit_or,ih]
    by_cases h : n = i
    · subst i; cases hf : f n <;> simp
    · simp only [show i < n+1 ↔ i < n by omega]
      cases hf : f n <;> simp [h]

def code (σ : Config I) := pack (fun i => (520093662:ℕ).testBit i && σ (atI i)) 30

theorem bit (σ : Config I) (i : ℕ) :
    (code σ).testBit i = ((520093662:ℕ).testBit i && σ (atI i)) := by
  rw [code,pack_bit]
  by_cases h : P i
  · simp only [decide_eq_true (smallP h), Bool.true_and]
  · simp [show (520093662:ℕ).testBit i = false from Bool.eq_false_iff.mpr h]

theorem bitP (σ : Config I) {i : ℕ} (h : P i) : (code σ).testBit i = σ (atI i) := by
  rw [bit,h,Bool.true_and]

theorem illegal_pair {x : ℕ} (h : legal x) {i j : ℕ} (hn : near i j)
    (hi : x.testBit i) : x.testBit j = false := by
  obtain ⟨_,he,hv⟩ := h i hi
  rcases hn with ⟨a,rfl⟩|⟨a,rfl⟩
  · change ((x >>> 1) &&& 243136462).testBit i = false at he
    simpa [a,add_comm] using he
  · change ((x >>> 6) &&& 8126430).testBit i = false at hv
    simpa [a,add_comm] using hv

theorem legal_of {σ : Config I}
    (hs : ∀ i j : ℕ, near i j → ¬(σ (atI i) ∧ σ (atI j))) : legal (code σ) := by
  intro i hi
  rw [bit,Bool.and_eq_true] at hi
  refine ⟨hi.1,?_,?_⟩
  · change ((code σ >>> 1) &&& 243136462).testBit i = false
    rw [Nat.testBit_and,Nat.testBit_shiftRight,add_comm]
    by_cases hh : H i
    · have h : near i (i+1) := .inl ⟨hh,rfl⟩
      have he := Bool.eq_false_iff.mpr (fun hx => hs i _ h ⟨hi.2,hx⟩)
      rw [bitP σ (near_props h).2.1,he,Bool.false_and]
    · simp [Bool.eq_false_iff.mpr hh]
  · change ((code σ >>> 6) &&& 8126430).testBit i = false
    rw [Nat.testBit_and,Nat.testBit_shiftRight,add_comm]
    by_cases hv : V i
    · have h : near i (i+6) := .inr ⟨hv,rfl⟩
      have he := Bool.eq_false_iff.mpr (fun hx => hs i _ h ⟨hi.2,hx⟩)
      rw [bitP σ (near_props h).2.1,he,Bool.false_and]
    · simp [Bool.eq_false_iff.mpr hv]

end XY.Square.Price
