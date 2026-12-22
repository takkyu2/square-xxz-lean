module

public import XXZ.SleetSmear

/-!
# Combining exponential tail bounds along a chain of comparisons
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

variable {v d n m : ℝ} {h : X → ℝ}

def Alarm (w : X → ℝ) (Z c n u : ℝ) (f g : X → ℝ) :=
  event w (fun x => u ≤ |f x - g x|) ≤ n * (Z * Real.exp (-c))

theorem Alarm.flip (hf : Alarm w Z c n u f g) : Alarm w Z c n u g f := by
  simpa only [Alarm,abs_sub_comm (g _) (f _)] using hf

theorem Alarm.next (hf : Alarm w Z c n u f g) (hw : ∀ x, 0 ≤ w x)
    (hg : Alarm w Z c m v g h) :
    Alarm w Z c (n+m) (u+v) f h := by
  have hh (x : X) (he : u+v ≤ |f x-h x|) : u ≤ |f x-g x| ∨ v ≤ |g x-h x| := by
    by_contra! hc
    linarith [abs_sub_le (f x) (g x) (h x)]
  unfold Alarm
  rw [add_mul]
  exact (event_mono hw hh).trans ((event_union hw _ _).trans (add_le_add hf hg))

theorem Alarm.tighten (hf : Alarm w Z c n u f g) (hw : ∀ x, 0 ≤ w x)
    (hz : 0 ≤ Z) (hn : 0 ≤ n) (hu : u ≤ v) (hd : d ≤ c) :
    Alarm w Z d n v f g := by
  refine (event_mono hw (fun x h => hu.trans h)).trans (le_trans hf ?_)
  gcongr

theorem Alarm.chain (hw : ∀ x, 0 ≤ w x) (F : ℕ → X → ℝ) (U : ℕ → ℝ)
    {l : ℕ} (h0 : Alarm w Z c n u f (F 0))
    (h : ∀ k, k < l → Alarm w Z c 1 (U k) (F k) (F (k+1))) :
    Alarm w Z c (n+l) (u + ∑ k ∈ range l, U k) f (F l) := by
  induction l with
  | zero => simpa using h0
  | succ l ih =>
    rw [sum_range_succ,← add_assoc,Nat.cast_succ,← add_assoc]
    exact (ih (fun k hk => h k (by omega))).next hw (h l (by omega))

end XY.Square.Sleet
