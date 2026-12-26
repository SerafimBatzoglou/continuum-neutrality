import PaperII.HighSecondCover

/-! # The finite game below a sealed prefix

This is the localized version of Moore.MasterChoice, GameRules and
GameAlong. A dense witness need only be reflected below one specific
master, so the set of all matching conditions need not itself be predense.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Set Moore.Traces
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i}
  (G : Geometry F) (C : AntichainChoice U) {X : Type*}

open Skolem.Tag

theorem localWitness (P : Cond F R → Prop) (V : Cond F R → X → Prop)
    (pd : ∀ p q, q ≤ p → P p → P q) (vd : ∀ p q, q ≤ p → ∀ x, V p x → V q x)
    (ex : ∀ p, P p → ∃ q ≤ p, ∃ x, V q x)
    (tags : X → Outputs (Tag A L U)) :
    Often fun S => ∀ p, Local G C S p → P p →
      ∃ q ≤ p, ∃ x, (tags x).val ⊆ S ∧ V q x := by
  let ok (p : Plan A L) (x : X) := ∃ r : Cond F R, r.plan = p ∧ V r x
  let D : DenseFamily A L U := fun p _ =>
    (¬∃ r : Cond F R, Through F i r.plan p ∧ P r) ∨ ∃ x, ok p x
  have d : Dense F i D := by
    intro p hp t
    by_cases yes : ∃ r : Cond F R, Through F i r.plan p ∧ P r
    · obtain ⟨r,le,pr⟩ := yes
      obtain ⟨q,l,x,h⟩ := ex r pr
      exact ⟨q.plan,t,q.good,through_trans F R.persistent l le,le_rfl,Or.inr ⟨x,q,rfl,h⟩⟩
    exact ⟨p,t,hp,through_self F i p,le_rfl,Or.inl yes⟩
  let choose (p : Plan A L) : Outputs (Tag A L U) :=
    if h : ∃ x, ok p x then tags h.choose else ⟨∅,countable_empty⟩
  have a : Often fun S : Set (Tag A L U) => ∀ t ∈ S, ∀ p, t = plan p → (choose p).val ⊆ S := by
    apply Often.in_set
    intro t
    cases t with
    | plan p =>
      apply (Often.include_set (choose p).property).mono
      rintro _ h _ e
      exact Tag.plan.inj e ▸ h
    | _ => exact Often.all (by simp)
  apply ((Often.include_one (dense D)).and a).mono
  rintro S ⟨nd,close⟩ p ⟨pos,h,g,m⟩ hp
  obtain ⟨r,t,nr,_,_,z,⟨q,hq,qp,qr⟩⟩ :=
    (m p le_rfl).apply pos D nd d (fun _ _ _ e => e)
  obtain ⟨v,rfl⟩ := R.cover hq
  have yes : ∃ x, ok r x := Or.resolve_left z (fun no => no ⟨v,qr,pd _ _ qp hp⟩)
  have known := close (plan r) nr r rfl
  rw [show choose r = tags yes.choose from dite_eq_left yes] at known
  obtain ⟨w,ew,hw⟩ := yes.choose_spec
  exact ⟨v,qp,yes.choose,known,vd w v (show Through F i v.plan w.plan by rw [ew];exact qr) _ hw⟩


open Moore.Game Moore.Reading Ordinal
variable {a b c : Game.O} (K : Cuts a b c)
open Forced (win Along)
variable (P : I → Forced.State a b c → Cond F R → Prop)
    (Bds : Forced.Limits a.ToType b.ToType c.ToType)

theorem startRule
    (down : ∀ ν, Forced.PayDown (P ν))
    (st : ∀ j : I, ∀ p, ∃ q ≤ p, ∃ ν > j, ∀ n, win (P ν) initial n q) :
    Often fun S => ∀ j ∈ (K.dom (points c S F)).mu, ∀ p, Local G C S p →
      ∃ q ≤ p, ∃ ν ∈ (K.dom (points c S F)).mu, j < ν ∧ ∀ n, win (P ν) initial n q := by
  apply Often.pointwise K.mu.le
  intro j
  apply (localWitness G C (R := R) (fun _ => True)
    (fun q ν => j < ν ∧ ∀ n, win (P ν) initial n q) (fun _ _ _ _ => trivial)
    (fun _ _ le _ z => ⟨z.1,fun n => Forced.down (down _) (z.2 n) le⟩)
    (fun p _ => st j p)
    (fun ν => ⟨{mark F U (up K.mu.le ν)},countable_singleton _⟩)).mono
  intro S h p m
  obtain ⟨q,l,ν,t,r⟩ := h p m trivial
  exact ⟨q,l,ν,t (mem_singleton _),r⟩

theorem stepRule
    (down : ∀ ν, Forced.PayDown (P ν)) (resp : Forced.Bounded P Bds) :
    Often fun S => ∀ ν ∈ (K.dom (points c S F)).mu, ∀ n : ℕ, ∀ s,
      (K.dom (points c S F)).Built s → ∀ l, (K.dom (points c S F)).Has l →
      (K.dom (points c S F)).Has (Bds.bound s l) ∧
        ∀ p, Local G C S p → win (P ν) s (n+1) p →
          ∃ q ≤ p, ∃ x e, (K.dom (points c S F)).Has x ∧ (K.dom (points c S F)).Has e ∧
            Forced.Respond P Bds ν n s l x e q := by
  apply Often.pointwise K.mu.le
  intro ν
  apply Often.count
  intro n
  apply Often.built K
  intro s
  apply Often.has K
  intro l
  let outs (t : Forced.Points a b c × Forced.Points a b c) : Outputs (Tag A L U) :=
    ⟨mark F U '' (K.coords t.1 ∪ K.coords t.2),
      (((K.coords_fin _).union (K.coords_fin _)).image _).countable⟩
  have h := localWitness G C (R := R) (win (P ν) s (n+1))
    (fun q (t : Forced.Points a b c × Forced.Points a b c) => Forced.Respond P Bds ν n s l t.1 t.2 q)
    (fun _ _ le w => Forced.down (down _) w le)
    (fun _ _ le _ z => ⟨z.1,z.2.1,z.2.2.1,Forced.down (down _) z.2.2.2 le⟩)
    (by
      intro p w
      obtain ⟨q,le,x,e,r⟩ := resp ν n s l p w
      exact ⟨q,le,(x,e),r⟩) outs
  apply ((Often.points_in (F := F) (K.coords_fin (Bds.bound s l)).countable).and h).mono
  rintro S ⟨h1,h2⟩
  refine ⟨K.coords_iff.mp h1,?_⟩
  intro p m w
  obtain ⟨q,le,⟨x,e⟩,sub,k⟩ := h2 p m w
  have r : K.coords x ∪ K.coords e ⊆ points c S F := image_subset_iff.mp sub
  exact ⟨q,le,x,e,K.coords_iff.mp (subset_union_left.trans r),
    K.coords_iff.mp (subset_union_right.trans r),k⟩


theorem insideAlong
    (down : ∀ ν, Forced.PayDown (P ν))
    (st : ∀ j : I, ∀ p, ∃ q ≤ p, ∃ ν > j, ∀ n, win (P ν) initial n q)
    (resp : Forced.Bounded P Bds) :
    Often fun S => ∀ p : Cond F R, Local G C S p →
      Along p fun d => Forced.Inside Bds (K.dom (points c S F)) (live P d) := by
  let x : I := ToType.mk ⟨0,omega_pos 1⟩
  let l : Forced.Points a b c := (Classical.choice (large_nonempty K.sizes.a),
    Classical.choice (large_nonempty K.sizes.largeB),Classical.choice (large_nonempty K.sizes.largeC))
  obtain ⟨rule,h⟩ := ((startRule G C K P down st).and (stepRule G C K P Bds down resp)).and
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
      fun q le => first j mj q (mp.down le)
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
      (fun q le => (step ν hν n s hs t ht).2 q (mp.down le))).mono
    intro d _ reply w
    obtain ⟨q,hq,u,e,mu,me,r⟩ := reply w
    exact ⟨u,e,mu,me,r.1,r.2.1,r.2.2.1,q,hq,r.2.2.2⟩
  have mx : x ∈ M.mu := inside (mem_insert _ _)
  exact (a.and b).mono fun _ _ r => ⟨⟨x,mx⟩,⟨l,K.coords_iff.mp
    ((subset_insert _ _).trans inside)⟩,fun hs t ht => (step x mx 0 _ hs t ht).1,
    r.1,fun hν hs w t ht => r.2 _ hν _ _ hs t ht w⟩


variable (H : Finset c.ToType → Sparse R c.ToType)
theorem ground_guard (steps : Base G i) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond F R)) (sm : κ ≤ Order.cof a.ToType) :
    Often fun S => ∀ p : Cond F R, Local G C S p →
      Along p fun d => Safe K H (points c S F) d := by
  let T : Forced.Requests (Cond F R) c.ToType := fun p t => (H t).output p
  let pay := Forced.pay K T
  have down := Forced.pay_down K T
  have st := Forced.starts K T cc sm (steps.protects K H)
  obtain ⟨L,hl⟩ := Forced.limits pay K.sizes cc sm down
  obtain ⟨rule,h⟩ := insideAlong G C K pay L down st hl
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
end PaperII.HighSecond
