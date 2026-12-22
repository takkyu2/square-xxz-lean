module

public import XXZ.KickJet

/-!
# Arbitrary finite sums on a common time scale
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kick

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pulse Faint Pulse.Iso

variable {z w : ℂ} {x y r s t a b c d C D E ε β u : ℝ} {n k : ℕ}
  {X : Type} [Fintype X] {A B T U V H : Op X} {φ : Op X →L[ℂ] ℂ}
  {v f g : Wave X}
variable {p q : Parameters} {L : ℕ} {ψ χ : Wave (Site L)} {Y : Op (Site L)}
variable {ι : Type} {F : Filter ι} {l : Road F p}
  {α β γ : Vecs l} {P Q R S M₁ M₂ : Ops l} {m j : Pts l} {r₁ : ι → ℝ}
variable {d : Clock l} {n₁ n₂ : ℕ} {G H₁ H₂ : ∀ i, Wave (Site (l.L i)) → ℝ}

theorem Flat.left (h : Flat d α) (n : ℕ) (hp : Bound l P) :
    Tendsto (fun i => Pulse.val (α i) (d.stop n i * P i) - Pulse.val (α i) (P i)) F (𝓝 0) := by
  have he := real_limit ((h.held n).pair (hp.map h.small))
  simpa only [sub_br,br_adj (d.stop n _),(d.herm n _).eq,mulVec_mulVec,br_ev,
    Complex.sub_re,Complex.zero_re,Pulse.val] using he

theorem Flat.right (h : Flat d α) (n : ℕ) (hp : Bound l P) :
    Tendsto (fun i => Pulse.val (α i) (P i * d.stop n i) - Pulse.val (α i) (P i)) F (𝓝 0) := by
  obtain ⟨a,ha⟩ := hp
  have he := real_limit (h.small.pair ((h.held n).map (A₁:=P) ha))
  simpa only [mulVec_sub,br_sub,mulVec_mulVec,br_ev,Complex.sub_re,Complex.zero_re,Pulse.val] using he

theorem Jet.mul (h : Jet d n₁ P H₁) (g : Jet d n₂ Q H₂) :
    Jet d (n₁+n₂) (link d n₁ n₂ P Q) (fun i v => H₁ i v + H₂ i v) := by
  refine ⟨(((stop_bound d n₁).mul g.size).add (h.size.mul (stop_bound d n₂))).add
    ((h.size.mul g.size).scale d),?_⟩
  intro α ha
  have he := ((((ha.left n₁ g.size).add (ha.right n₂ h.size)).add
    ((h.size.mul g.size).zero ha.unit d.sq0)).add (h.trace α ha)).add (g.trace α ha)
  simp only [add_zero] at he
  refine he.congr fun i => ?_
  rw [link,val_add,val_add,val_scale]
  ring

theorem Jet.change (h : Jet d n P H₁) (he : ∀ α, Flat d α →
    Tendsto (fun i => H₁ i (α i)-H₂ i (α i)) F (𝓝 0)) : Jet d n P H₂ := by
  refine ⟨h.size,fun α hα => ?_⟩
  simpa only [sub_add_sub_cancel,add_zero] using (h.trace _ hα).add (he _ hα)

theorem Code.change (h : Code d H₁) (he : ∀ α, Flat d α →
    Tendsto (fun i => H₁ i (α i)-H₂ i (α i)) F (𝓝 0)) : Code d H₂ := by
  obtain ⟨n,P,hn,hp,hs⟩ := h
  exact ⟨n,P,hn,hp.change he,hs⟩

theorem Code.eq (h : Code d H₁) (he : ∀ᶠ i in F, ∀ v, H₁ i v = H₂ i v) :
    Code d H₂ := by
  apply h.change
  intro α _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with i hi
  rw [hi,sub_self]

theorem Code.add (h : Code d H₁) (g : Code d H₂) :
    Code d (fun i v => H₁ i v + H₂ i v) := by
  obtain ⟨n,P,hn,hp,hu⟩ := h
  obtain ⟨k,Q,hk,hq,hv⟩ := g
  refine ⟨n+k,_,Nat.add_pos_left hn k,hp.mul hq,?_⟩
  filter_upwards [hu,hv] with i hi hj
  rw [← main_mul]
  exact hi.mul hj

theorem empty (d : Clock l) : Code d (fun _ _ => 0) := by
  refine ⟨1,fun _ => 0,by decide,⟨⟨0,Eventually.of_forall fun _ => (norm_zero).le⟩,?_⟩,?_⟩
  · intro α _
    simp [Pulse.val,ev,tendsto_const_nhds]
  simpa [main] using d.stable 1

theorem code_sum {J : Type} (s : Finset J) (f : J → ProbeValue l)
    (h : ∀ j ∈ s, Code d (f j)) : Code d (fun i v => ∑ j ∈ s, f j i v) := by
  induction s using Finset.induction_on with
  | empty => simpa using empty d
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self ..)).add (ih fun _ hi => h _ (mem_insert_of_mem hi))

end XY.Square.Kick
