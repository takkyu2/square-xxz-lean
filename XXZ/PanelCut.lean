module

public import XXZ.FaultUniform
public import XXZ.TileCost

/-!
# Cutting the periodic box on a fixed row and column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Blocks
open scoped Fin.CommRing symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {v : RealWave L} {e : Edge L}

def place (x : Site L) : Blocks.Tile (L+3) (L+3) := x

def rim (x : Site L) := x.1 = 0 ∨ x.2 = 0

def Frozen (v : RealWave L) : Prop :=
  ∀ σ τ, v σ ≠ 0 → v τ ≠ 0 → ∀ x, rim x → σ x = τ x

def vect (v : RealWave L) : Wave (Site L) := fun σ => v σ

def panel (v : RealWave L) : Wave (Blocks.Tile (L+3) (L+3)) := vect v

theorem neighbor_code (x : Site L) (a : Bool) :
    low (L+3) (L+3) (origin (place x) + step a) = place (tip (x,a)) := by
  rw [show ∀ y z, low (L+3) (L+3) (y+z) = low (L+3) (L+3) y + low (L+3) (L+3) z by
    intro y z; ext <;> simp [low],low_origin]
  rfl

theorem seam_rim (x : Site L) (a : Bool)
    (h : high (L+3) (L+3) (origin (place x) + step a) ≠ 0) : rim (tip (x,a)) := by
  obtain ⟨x,y⟩ := x
  have hx := x.val_lt
  have hy := y.val_lt
  change x.val < L+3 at hx
  change y.val < L+3 at hy
  cases a
  · have he : x.val+1 = L+3 := by
      by_contra hn
      have hl : (x.val:ℤ)+1 < ((L+3:ℕ):ℤ) := by omega
      have ht : (y.val:ℤ) < ((L+3:ℕ):ℤ) := by omega
      apply h
      change high _ _ (((x.val:ℤ),(y.val:ℤ)) + step false) = 0
      ext <;> simp only [high,step,Bool.false_eq_true,ite_false,Prod.fst_add,Prod.snd_add,
        Prod.fst_zero,Prod.snd_zero,add_zero] <;> apply Int.ediv_eq_zero_of_lt <;> omega
    left
    have hz := congrArg (Nat.cast (R := Coord L)) he
    rw [ZMod.natCast_self,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at hz
    simpa [tip,project,step] using hz
  · have he : y.val+1 = L+3 := by
      by_contra hn
      have hl : (y.val:ℤ)+1 < ((L+3:ℕ):ℤ) := by omega
      have ht : (x.val:ℤ) < ((L+3:ℕ):ℤ) := by omega
      apply h
      change high _ _ (((x.val:ℤ),(y.val:ℤ)) + step true) = 0
      ext <;> simp only [high,step,ite_true,Prod.fst_add,Prod.snd_add,
        Prod.fst_zero,Prod.snd_zero,add_zero] <;> apply Int.ediv_eq_zero_of_lt <;> omega
    right
    have hz := congrArg (Nat.cast (R := Coord L)) he
    rw [ZMod.natCast_self,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] at hz
    simpa [tip,project,step] using hz

theorem present (p : Blocks.Tile (L+3) (L+3)) : ∃ x : Site L, p = place x := ⟨p,rfl⟩

theorem no_double (hs : Supported v) (e : Edge L) :
    joint (pureMoments (vect v)) e.1 (tip e) = 0 := by
  rw [joint_number]
  apply sum_eq_zero
  intro σ _
  by_cases hn : v σ = 0
  · simp [vect,hn]
  exact ite_eq_right (hs σ hn e)

theorem bare (x : Site L) (hx : ∀ σ, v σ ≠ 0 → σ x ≠ true) :
    pureMoments (vect v) [(x,true),(x,false)] = 0 := by
  rw [pureMoments,hop_word,ev]
  apply sum_eq_zero
  intro σ _
  rw [number_action]
  by_cases hn : v σ = 0
  · simp [vect,hn]
  · simp [hx σ hn]

theorem across (hs : Supported v) (hf : Frozen v) (e : Edge L) (he : rim (tip e)) :
    pureMoments (vect v) [(e.1,true),(e.1,false)] *
    pureMoments (vect v) [(tip e,true),(tip e,false)] = 0 := by
  by_cases hh : ∀ σ, v σ ≠ 0 → σ (tip e) ≠ true
  · rw [bare _ hh,mul_zero]
  push Not at hh
  obtain ⟨σ,hσ,ht⟩ := hh
  suffices ∀ τ, v τ ≠ 0 → τ e.1 ≠ true by rw [bare _ this,zero_mul]
  exact fun τ hτ hx => hs τ hτ e ⟨hx,(hf _ _ hτ hσ _ he).trans ht⟩

theorem panel_hard (hn : mass (panel v) = 1) (hs : Supported v) (hf : Frozen v) :
    HardSquare (avg (panel v)) := by
  apply tile_hard hn
  intro p a
  obtain ⟨x,hx⟩ := present p
  rw [hx]
  by_cases he : high (L+3) (L+3) (origin (place x) + step a) = 0
  · have ht := Blocks.split (L+3) (L+3) (origin (place x) + step a)
    rw [he,neighbor_code,show chunk (L+3) (L+3) 0 = 0 by ext <;> simp [chunk],add_zero] at ht
    rw [← ht,tile_same]
    exact no_double hs (x,a)
  · rw [joint,(tile_seam _ _ _ he).2,neighbor_code]
    exact (congrArg Complex.re (across hs hf (x,a) (seam_rim x a he))).trans Complex.zero_re

end XY.Square.Walls
