module

public import XXZ.LoomReversal

/-!
# Unrestricted cylinder weights, a source rail and the two physical shifts
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

open XY.Square.Weld.Frame

variable {L R : StripLabels} {l r : Wing ℤ} {f : Chart} {P : Words} {u : Tape ℤ}


variable (h : ∀ i : Site, p.Suitable i)

def reserve (k : ℕ) (l r : Wing ℤ) (i : ℤ) :=
  massV (p.bundle h) p.display k l r i + 7*(p.bundle h).m

theorem reserve_flip (k : ℕ) (l r : Wing ℤ) (i : ℤ) :
    p.reserve h k l r i = p.reserve h k r l i := by
  rw [reserve,reserve,mass_flip]

theorem source_rail (hf : p.Painted k f) (hl : p.inhabited k l) (hr : p.inhabited k r) :
    ∃ x : Rail Wide 6, rowAt p.readAll k x = rowV l r 1 := by
  obtain ⟨a⟩ := hl
  obtain ⟨b⟩ := hr
  let F (x : Wing Site) : Wing Wide := (.inl x.1,.inl x.2.1,.inl x.2.2)
  refine ⟨rowV (F (spread a)) (F (spread b)) (f 1 0),?_⟩
  rw [readV,hf]
  exact congrArg₂ (fun x y => rowV x y 1) (paint_spread a) (paint_spread b)

theorem reserve_eq (g : (p.bundle h).Ready) (k : ℕ) (l r : Wing ℤ) (i : ℤ) :
    (p.large h).upper p.readAll k (rowV l r i) = p.reserve h k l r i := by
  rw [large,readAll,Bundle.extendUpper _ _ _ g,upperV,reserve]

structure Placement (k j : ℕ) (f : Chart) (l r : Wing ℤ)
    (L R : StripLabels) (s : Bid n) : Prop where
  visible : Function.Injective (assigned L R n)
  chart : shows n s.d l r L R
  enter : p.steps n s.d L R s.P f (send k j 1)
  leave : p.steps n s.d L R s.Q f (mark k (-1))

theorem deposit {j : ℕ} {e : ℝ} {s : Bid n}
    (g : (p.bundle h).Ready) (ga : (p.bundle h).Allowed p.display 8)
    (hk : k ≤ 8) (hj : j ≤ 8) (hn : k ≠ j)
    (hf : Separated f) (ht : p.Painted k f)
    (hl : p.inhabited k l) (hr : p.inhabited k r)
    (v : p.Placement k j f l r L R s)
    (hs : s.Paid (p.reserve h k l r 1) (p.reserve h k l r 0) e)
    (hx : Nearby (p.contact h k f l r L R n) s.H) :
    (p.large h).Cell p.readAll k (send k j center) (mark k (-center)) (rowV l r 1) e := by
  obtain ⟨z,hz⟩ := p.source_rail ht hl hr
  have hc : ∀ a i, 8 < i → p.readAll a i = 0 :=
    ((p.bundle h).extendAllowed p.display hiddenBit ga extraBits extraCut).cut
  have hm : send k j (1:ℤ) k = -1 := by simp [send,mark,hn]
  have hu : mark k (-1:ℤ) k = -1 := by simp [mark]
  have ha := p.local_move z hz ht v.chart hs.inward v.enter hc
    (fun i hi => by simp [send,mark,show i ≠ k by omega,show i ≠ j by omega]) hm
  have hb := p.local_move z hz ht v.chart hs.removal v.leave hc
    (fun i hi => by simp [mark,show i ≠ k by omega]) hu
  rw [bump_send] at ha
  rw [bump_mark] at hb
  refine ⟨Surround p.display k l r,Fin n,inferInstance,inferInstance,inferInstance,
    windowV f (assigned L R n),above s.d,z,rowV l r 0,moves hs.inward,moves hs.removal,
    s.tau,s.sigma,s.rate,s.skew hs.inward hs.removal,
    window_inj f _ hf v.visible,window_keeps f _,ha,hb,hz,?_,hs.valid.prices.2.1,
    hs.valid.prices.1,Bid.skew_correct _ _ hs.valid hs.opposite,?_⟩
  · intro i
    rw [← bump_send]
    exact vertical_bit hm l r i
  rw [p.reserve_eq h g,p.reserve_eq h g]
  exact hs.enough _ (p.contact_pos h g) hx

end Board

end XY.Square.Weld.Loom
