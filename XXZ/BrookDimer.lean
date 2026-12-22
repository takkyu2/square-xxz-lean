module

public import XXZ.BrookScale

/-!
# Even spatial cells are unions of complete dimers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Brook

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Canal Shoal Frost Disk Pier
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

theorem paired_index (q : Facet.Partition N) (hq : Even q.width) (i : Fin N) (hi : 2 ∣ i.val) :
    Region.index q i = Region.index q (i+1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (slot q.size).surjective i
  rw [slot_val] at hi
  have hh : 2 ∣ q.width*a.val := dvd_mul_of_dvd_left (even_iff_two_dvd.mp hq) _
  have he := even_iff_two_dvd.mp hq
  have hb : b.val+1 < q.width := by omega
  rw [← slot_step q a b hb,index_eq,index_eq]

omit [NeZero N] in
theorem zone_dimer (p : Layout L N) (he : Even p.x.width) (i : Fin N) (x : Site L)
    (hx : left x) : zone p i x = zone p i (tip (x,false)) := by
  have ht : tip (x,false) = (x.1+1,x.2) := by ext <;> simp [tip,XY.step,project]
  rw [ht,zone,zone]
  exact Prod.ext rfl (Prod.ext (paired_index p.x he x.1 hx) rfl)

end XY.Square.Brook
