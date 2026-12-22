module

public import XXZ.GaleClock

/-!
# Propagation along a time column in a band with at most one turn
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {z d : ℕ} [NeZero d] {h : p.t.width=z*d} {j : p.Blocks} {w : Fin z}
  {x : Site L}

theorem time_all (he : ∀ i ∈ run h j w, node u i x = node u (i+1) x)
    {k : ℕ} (hk : k ≤ d) :
    node u (timeAt h j w 0) x = node u (timeAt h j w k) x := by
  apply const_from (fun a => node u (timeAt h j w a) x) (Nat.zero_le _)
  intro i _ hi
  let a : Fin d := ⟨i,hi.trans_le hk⟩
  change node u (timeAt h j w i) x = node u (timeAt h j w (a.val+1)) x
  rw [time_succ,timeAt,dite_eq_left a.isLt]
  exact he _ (beat_mem h j w a)

theorem flat.wire (hf : flat p j u (run h j w)) (hx : x ∈ ground p j) (a : Fin d) :
    node u (timeAt h j w 0) x = node u (beat h j w a) x := by
  have he := time_all (h:=h) (w:=w) (x:=x) (j:=j) (u:=u)
    (fun i hi => steady hx (hf i hi)) a.isLt.le
  conv_rhs at he => simp only [timeAt,dite_eq_left a.isLt]
  exact he

theorem single.wire (hs : single p j u (run h j w)) (hx : x ∈ ground p j)
    (he : node u (timeAt h j w 0) x = node u (timeAt h j w d) x) (a : Fin d) :
    node u (timeAt h j w 0) x = node u (beat h j w a) x := by
  let f := fun k => node u (timeAt h j w k) x
  have hh (k : ℕ) (hk : k < d) (hn : f k ≠ f (k+1)) : bend p j u (beat h j w ⟨k,hk⟩) := by
    by_contra hz
    apply hn
    rw [show f (k+1) = node u (beat h j w ⟨k,hk⟩ + 1) x from
      congrArg (fun i => node u i x) (time_succ h j w ⟨k,hk⟩)]
    rw [show f k = node u (beat h j w ⟨k,hk⟩) x by simp [f,timeAt,hk]]
    exact steady hx hz
  have hy (i : ℕ) (hi : i < d) (k : ℕ) (hk : k < d)
      (ha : f i ≠ f (i+1)) (hb : f k ≠ f (k+1)) : i = k :=
    congrArg Fin.val (beat_eq (hs _ (beat_mem h j w ⟨i,hi⟩) _ (beat_mem h j w ⟨k,hk⟩)
      (hh i hi ha) (hh k hk hb))).2
  have hv := return_same f he hy a.isLt.le
  change f 0 = node u (beat h j w a) x
  exact hv.trans (by simp only [f,timeAt,dite_eq_left a.isLt])

end XY.Square.Gale
