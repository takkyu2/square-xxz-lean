module

public import XXZ.GaleWire

/-!
# Propagating a common label across successive bands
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

variable {z d : ℕ} [NeZero z] [NeZero d] {h : p.t.width=z*d} {j : p.Blocks}
  {D : Mask L N}

def Filled (h : p.t.width=z*d) (j : p.Blocks) (u : Story L N) :=
  ∀ w, flat p j u (run h j w) → ∀ x ∈ ground p j, ∀ y ∈ ground p j,
    node u (timeAt h j w 0) x = node u (timeAt h j w 0) y

variable {r' : Component u}

theorem advance (hp : Sleet.Fits p n B) (hb : 2 ≤ B) (hc : clear h j (rub D u))
    (hd : weak D) (hf : Filled h j u) {w k : Fin z} (hk : k.val = w.val+1)
    (hu : ∀ x ∈ ground p j, node u (timeAt h j w 0) x = r') :
    ∀ x ∈ ground p j, node u (timeAt h j k 0) x = r' := by
  intro x hx
  by_cases hv : flat p j u (run h j w)
  · rw [← time_next h j hk]
    exact (time_all (h:=h) (w:=w) (j:=j) (fun i hi => steady hx (hv i hi)) le_rfl).symm.trans
      (hu _ hx)
  obtain ⟨y,hy,he⟩ := away hp hb (hc.one hd w)
  rw [hf k (hc.after hd hk hv) _ hx _ hy,← time_next h j hk]
  exact (time_all he le_rfl).symm.trans (hu _ hy)

theorem iterate {z : ℕ} [NeZero z] {P : Fin z → Prop} (h₀ : P 0)
    (hs : ∀ w k : Fin z, k.val=w.val+1 → P w → P k) (k : Fin z) : P k := by
  suffices ∀ n, ∀ hn : n < z, P ⟨n,hn⟩ from this k.val k.isLt
  intro n
  induction n with
  | zero => exact fun _ => h₀
  | succ n ih => exact fun hn => hs ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl (ih (by omega))

end XY.Square.Gale
