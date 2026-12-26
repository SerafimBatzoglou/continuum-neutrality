import Moore.GameRules

/-!
A countable collection of requirements on a descending sequence
suffices to obtain internal responses to every internal request.
-/
namespace Moore.Iteration.Skolem
open Set Moore.Traces Moore.Game Moore.Reading Ordinal
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U] [Nonempty U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i}
  {G : Geometry F} {C : AntichainChoice U}
  {a b c : Game.O} (K : Cuts a b c)

open Forced (Along win)
variable (G : Geometry F) (C : AntichainChoice U)
    (P : I → Forced.State a b c → Cond F R → Prop)
    (Bds : Forced.Limits a.ToType b.ToType c.ToType)


theorem inside_along
    (down : ∀ ν, Forced.PayDown (P ν))
    (st : ∀ j : I, ∀ p, ∃ q ≤ p, ∃ ν > j, ∀ n, win (P ν) initial n q)
    (resp : Forced.Bounded P Bds) :
    Often fun S => ∀ p : Cond F R, InternalAt G C S p →
      Along p fun d => Forced.Inside Bds (K.dom (points c S F)) (live P d) := by
  let x : I := ToType.mk ⟨0,omega_pos 1⟩
  let l : Forced.Points a b c := (Classical.choice (large_nonempty K.sizes.a),
    Classical.choice (large_nonempty K.sizes.largeB),Classical.choice (large_nonempty K.sizes.largeC))
  obtain ⟨rule,h⟩ := ((start_rule K G C P down st).and (step_rule K G C P Bds down resp)).and
    (Often.points_in (F := F) ((K.coords_fin l).insert (up K.mu.le x)).countable)
  refine ⟨rule,?_⟩
  intro S cnt closed p mp
  obtain ⟨⟨first,step⟩,inside⟩ := h S cnt closed
  let M := K.dom (points c S F)
  have y := points_count (F := F) (c := c) cnt
  have small : M.mu.Countable := y.preimage (up_mono K.mu.le).injective
  have a : Along p fun d => ∀ j ∈ M.mu, ∃ ν ∈ M.mu, j < ν ∧ ∀ n, live P d ν n initial := by
    apply Along.each small
    intro j mj
    let r := {q | ∃ ν ∈ M.mu, j < ν ∧ ∀ n, win (P ν) initial n q}
    have dense : ∀ q ≤ p, ∃ v ≤ q, v ∈ r :=
      fun q le => first j mj q (InternalAt.down G C mp le)
    apply (Along.one r dense).mono
    rintro d _ ⟨q,hq,ν,hν,lt,w⟩
    exact ⟨ν,hν,lt,fun n => ⟨q,hq,w n⟩⟩
  have b : Along p fun d => ∀ ν ∈ M.mu, ∀ n : ℕ, ∀ s, M.Built s → ∀ t, M.Has t →
      live P d ν (n+1) s →
        ∃ u e, M.Has u ∧ M.Has e ∧ t ≤ u ∧ Below u e ∧
          e ≤ Bds.bound s t ∧ live P d ν n (play s t u e) := by
    apply Along.each small
    intro ν hν
    apply Along.count
    intro n
    apply Along.each (K.built_count y)
    intro s hs
    apply Along.each (K.has_count y)
    intro t ht
    let V (q : Cond F R) := ∃ u e, M.Has u ∧ M.Has e ∧ Forced.Respond P Bds ν n s t u e q
    apply (Along.respond (p := p) (win (P ν) s (n+1)) V
      (fun _ _ le w => Forced.down (down _) w le)
      (fun q le => (step ν hν n s hs t ht).2 q (InternalAt.down G C mp le))).mono
    intro d _ reply w
    obtain ⟨q,hq,u,e,mu,me,r⟩ := reply w
    exact ⟨u,e,mu,me,r.1,r.2.1,r.2.2.1,q,hq,r.2.2.2⟩
  have mx : x ∈ M.mu := inside (mem_insert _ _)
  exact (a.and b).mono fun _ _ r => ⟨⟨x,mx⟩,⟨l,K.coords_iff.mp
    ((subset_insert _ _).trans inside)⟩,fun hs t ht => (step x mx 0 _ hs t ht).1,
    r.1,fun hν hs w t ht => r.2 _ hν _ _ hs t ht w⟩

variable (H : Finset c.ToType → Sparse R c.ToType)
    {C0 : AntichainChoice Unit} {extra : Rule (Tag A L Unit)}

def Safe (Y : Set c.ToType) (d : Set (Cond F R)) : Prop :=
  InitialMu Y → ∀ (ι : Type) [Finite ι] (D : ι → LadderTable), Cuts.Ladders a b Y D →
    ∀ target : ℕ → Bool, ∃ q ∈ d, ∃ t : Finset c.ToType, ↑t ⊆ Y ∧
      ∀ r ≤ q, ∀ X, InitialMu X → X ⊆ Y → ↑t ⊆ X → X ⊆ (H t).output r →
        ∀ j, Pass (D j) a b K.mu X Y target

theorem ground_guard (steps : Successors G C0 extra i) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond F R)) (sm : κ ≤ Order.cof a.ToType) :
    Often fun S => ∀ p : Cond F R, InternalAt G C S p →
      Along p fun d => Safe K H (points c S F) d := by
  let T : Forced.Requests (Cond F R) c.ToType := fun p t => (H t).output p
  let pay := Forced.pay K T
  have down := Forced.pay_down K T
  have st := start_from_masters K steps H cc sm
  obtain ⟨L,hl⟩ := Forced.limits pay K.sizes cc sm down
  obtain ⟨rule,h⟩ := inside_along K G C pay L down st hl
  refine ⟨rule,?_⟩
  intro S cnt cl p mp
  let Y := points c S F
  have cy : Y.Countable := points_count cnt
  obtain ⟨l,hi⟩ := Forced.above K cy
  have last : Along p fun d => ∀ ν ∈ (K.dom Y).mu, ∀ s,
      (K.dom Y).Built s → live pay d ν 1 s →
      ∃ q ∈ d, ∃ x e, pay ν (play s l x e) q := by
    apply Along.each (cy.preimage (up_mono K.mu.le).injective)
    intro ν _
    apply Along.each (K.built_count cy)
    intro s _
    apply Along.respond (win (pay ν) s 1) (fun q => ∃ x e, pay ν (play s l x e) q)
      (fun _ _ le w => Forced.down (down _) w le)
    intro q _ w
    obtain ⟨v,lq,x,e,z⟩ := hl ν 0 s l q w
    exact ⟨v,lq,x,e,z.2.2.2⟩
  apply ((h S cnt cl p mp).and last).mono
  intro d _ hd hy ι inst D good target
  exact Forced.guards K T hy good hd.1 hi hd.2 target

end
end Moore.Iteration.Skolem
