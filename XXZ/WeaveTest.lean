module

public import XXZ.WeavePlot

/-!
# Simultaneous tests on prescribed cell families and parameters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}

def loss (a r : ℝ) (k : ℕ) := 4*((2*r/a)^k)^2

theorem loss_pos (a r : ℝ) (k : ℕ) : 0 ≤ loss a r k := by unfold loss; positivity

def Sample (ψ : Wave (Site L)) (a r : ℝ) (u w : ℕ) :=
  ∀ k : ℕ, 0 < k → ∀ S T : Finset (Site L), Disjoint S T →
    u*(k+4)^2 ≤ S.card → u*(k+4)^2 ≤ T.card →
    ∀ o, (∀ x ∈ S ∪ T, Cloud.Inside w (o+x)) →
    Sure ψ (loss a r k) (Deletion.survives ψ S T (Deletion.rate S T) a r k)

theorem sample (ht : Deletion.test p q u d r L t)
    (hg : FieldGround q.1 q.2.1 q.2.2 t D L ψ) :
    Sample ψ (Cloud.level p) r u (u^(d+1)) := by
  intro k hk S T hd hs ht' o hi
  exact ht D ψ hg k hk S T hd (by exact_mod_cast hs) (by exact_mod_cast ht') o hi

def InView (U : Y → Finset (Site L)) (A : Finset Y) (w : ℕ) :=
  ∃ o, ∀ i ∈ A, ∀ x ∈ U i, Cloud.Inside w (o+x)

theorem InView.sub (hv : InView U A w) (h : B ⊆ A) : InView U B w :=
  let ⟨o,ho⟩ := hv
  ⟨o,fun i hi => ho i (h hi)⟩

theorem Plot.sure (hp : Plot U A T n s) (ht : Sample ψ a r u w) (hk : 0 < k)
    (hB : B ⊆ A) (hC : C ⊆ A) (hb : u*(k+4)^2 ≤ B.card*s) (hc : u*(k+4)^2 ≤ C.card*s)
    (hv : InView U (B ∪ C) w) : Sure ψ (loss a r k) (checked ψ U B C a r k) := by
  by_cases hd : Disjoint B C
  · obtain ⟨o,ho⟩ := hv
    have hh : ∀ x ∈ B.biUnion U ∪ C.biUnion U, Cloud.Inside w (o+x) := by
      intro x hx
      rw [← union_biUnion] at hx
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
      exact ho i hi x he
    have hs := ht k hk _ _ (hp.disjoint hB hC hd) (by rw [hp.size hB]; exact hb)
      (by rw [hp.size hC]; exact hc) o hh
    exact hs.mono le_rfl fun _ h _ => h
  exact (Sure.valid ψ (P:=checked ψ U B C a r k) fun _ he => (hd he).elim).mono
    (loss_pos ..) fun _ h => h

def tested (ψ : Wave (Site L)) (U : Y → Finset (Site L)) (F : Finset Y)
    (b : ℕ) (a r : ℝ) (k : ℕ) (σ : Config (Site L)) :=
  ∀ B ∈ F.powersetCard b, ∀ C ∈ F.powersetCard b, checked ψ U B C a r k σ

theorem Plot.all (hp : Plot U A T n s) (ht : Sample ψ a r u w) (hk : 0 < k)
    (hF : F ⊆ A) (hb : u*(k+4)^2 ≤ b*s) (hv : InView U F w) :
    Sure ψ (((F.card:ℝ)^b)^2 * loss a r k) (tested ψ U F b a r k) := by
  have hs (B) (hB : B ∈ F.powersetCard b) (C) (hC : C ∈ F.powersetCard b) :
      Sure ψ (loss a r k) (checked ψ U B C a r k) := by
    obtain ⟨hi,hi'⟩ := mem_powersetCard.mp hB
    obtain ⟨hj,hj'⟩ := mem_powersetCard.mp hC
    exact hp.sure ht hk (hi.trans hF) (hj.trans hF) (by rwa [hi']) (by rwa [hj'])
      (hv.sub (union_subset hi hj))
  have he : ((F.powersetCard b).card:ℝ) ≤ (F.card:ℝ)^b := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow _ _
  apply (Sure.bunch (F.powersetCard b) _ fun B hB => Sure.bunch _ _ (hs B hB)).mono _ (fun _ h => h)
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (loss_pos ..)

end XY.Square.Weave
