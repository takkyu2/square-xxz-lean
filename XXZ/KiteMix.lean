module

public import XXZ.KiteTime

/-!
# Mixing a selected time and its mirror with the uniform average
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def probeAt (p : Layout L N) (k : Fin p.t.width)
    (i : Bool × Bool × Fin p.t.width) :=
  if i.1 then (if i.2.1 then k.rev else k) else i.2.2

theorem probe_mean (p : Layout L N) (k : Fin p.t.width) (f : Fin p.t.width → ℝ) :
    4*uniform (fun i => f (probeAt p k i)) = f k + f k.rev + 2*uniform f := by
  have hb (g : Bool → ℝ) : uniform g = (g true+g false)/2 := by
    simp [uniform]
  rw [take_product,hb,take_product,take_product,hb,hb]
  simp only [probeAt,ite_true,Bool.false_eq_true,ite_false,uniform_const]
  ring

theorem lower {j : p.Blocks} {v : Film L N} {k : Fin p.t.width}
    (h : p.hit (fails (choice p k) a) j v) :
    a ≤ 4*uniform (fun i => |arrival p (probeAt p k i) v j|) := by
  obtain ⟨b,hb⟩ := h
  let F := reading p v j
  have he : |F 0 - uniform F| ≤ uniform (fun i => |F 0-F i|) := by
    have hh := uniform_abs (fun i => F 0-F i)
    rwa [uniform_sub,uniform_const] at hh
  have hh : a < |F (if b then k.rev else k)-uniform F| := by
    rwa [gap,mean] at hb
  have hg := hh.trans_le (abs_sub_le _ (F 0) _)
  rw [abs_sub_comm _ (F 0)] at hg
  have hu := probe_mean p k (fun i => |F 0-F i|)
  change a ≤ 4*uniform (fun i => |F 0-F (probeAt p k i)|)
  rw [hu]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hg <;>
    linarith only [he,hg,abs_nonneg (F 0-F k),abs_nonneg (F 0-F k.rev),abs_nonneg (F 0-uniform F)]

end XY.Square.Kite
