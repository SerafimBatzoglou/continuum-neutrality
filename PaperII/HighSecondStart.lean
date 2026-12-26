import PaperII.HighSecondBegin

/-! # Lifting the fusion requests through the first side condition

At stage one the preparation block is independent of the finite side
record. Project the dense sets using each internal bare side record in
turn. Close the hull only under answers to the countable list of finite
requests available at each of its preparation conditions.
-/
namespace PaperII.HighSecond.Begin
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Traces Set Moore.Branches
open Skolem.Tag
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z}
  [PartialOrder B] [OrderTop B] {H : Skeleton A L B} {M : O → Signals A L}
  {X Y : Type} [Preorder Y] [OrderTop Y] {U : Type} [Preorder U]
  {g : Gate (F H M) U} {T : Begin H M X Y} {b : Finset (X × Bool)}
  {G : Geometry (F H M)} {C : AntichainChoice U} {S : Set (Tag A L U)}

structure Bridge (T : Begin H M X Y) (g : Gate (F H M) U) (b : Finset (X × Bool)) where
  pack : U → Board X
  fits : ∀ p t, g.fit p t → (T.atOne p).Sees b (pack t)
  lift : ∀ p t, (T.atOne p).Sees b t → ∃ u, g.fit p u ∧ pack u = t
  mono : ∀ {s t}, s ≤ t → pack s ≤ pack t
  compatible : ∀ s t, Continuum.Compatible (pack s) (pack t) → Continuum.Compatible s t

def tcode (T : Begin H M X Y) (U : Type) (p : Prep X Y) : Tag A L U :=
  plan (T.put (bare ∅) p)

theorem tcode_inj (T : Begin H M X Y) (U : Type) :
    Function.Injective (tcode T U) := by
  intro p q e
  have z := congrArg T.atOne (Tag.plan.inj e)
  simpa only [T.at_put] using z

def Inside (T : Begin H M X Y) (S : Set (Tag A L U)) := T.tcode U ⁻¹' S

theorem indexed {α β : Type*} (f : α → β) (inj : Function.Injective f)
    {P : α → Set β → Prop} (h : ∀ a, Often (P a)) :
    Often fun S => ∀ a, f a ∈ S → P a S :=
  Often.finite (fun S => f ⁻¹' S) (fun _ c => c.preimage inj)
    (fun _ a k => ⟨{f a},singleton_subset_iff.mpr k,finite_singleton _,mem_singleton _⟩) h

def Applicable (g : Gate (F H M) U) (w : Plan A L) (D : DenseFamily A L U) :=
  Good (F H M) 1 w ∧ (w.data 1).block = none ∧ Regional g 1 D

variable (J : Bridge T g b)

def ask (J : Bridge T g b) (w : Plan A L) (D : DenseFamily A L U)
    (r : Prep X Y) (t : Board X) :=
  ∃ v u, Good (F H M) 1 v ∧ Through (F H M) 1 v w ∧
    D v u ∧ T.atOne v = r ∧ J.pack u = t

def request (J : Bridge T g b) (S : Set (Tag A L U)) (w : Plan A L) (D : DenseFamily A L U)
    (r : Prep X Y) (t : Board X) :=
  ∃ v u, plan v ∈ S ∧ factor u ∈ S ∧ Good (F H M) 1 v ∧ Through (F H M) 1 v w ∧
    D v u ∧ T.atOne v = r ∧ J.pack u = t

theorem denseAt {w : Plan A L} {D : DenseFamily A L U} (app : Applicable g w D)
    (p : Prep X Y) (s : Board X) (h : p.Sees b s) :
    ∃ r ≤ p, ∃ t ≤ s, r.Sees b t ∧ ask J w D r t := by
  have l : p ≤ T.atOne w := by rw [atOne,app.2.1,T.nil];exact le_top
  obtain ⟨u,uw⟩ := T.install le_rfl app.1 l
  obtain ⟨v,f,e⟩ := J.lift (T.put w p) s (by rw [T.at_put];exact h)
  obtain ⟨z,t,k,a,c,m,d⟩ := app.2.2 _ u v f
  exact ⟨_,(T.down a).trans_eq (T.at_put _ _),_,(J.mono c).trans_eq e,J.fits _ _ m,
    z,t,k,through_trans _ (H.persistent M) a uw,d,rfl,rfl⟩

theorem closedResponse (w : Plan A L) (D : DenseFamily A L U)
    (app : Applicable g w D) (p : Prep X Y) (h : Request X) (rd : Request.Ready p.tree b h)
    (ok : Request.Legal p.tree h) :
    Often fun S => ∃ q ∈ T.Inside S, q ≤ p ∧ Exact p.tree q.tree ∧
      Seal.Meets (request J S w D) p h q := by
  obtain ⟨q,k,f,r,t,l,⟨v,u,g,a,d,eq,e⟩,m,n⟩ := Seal.answer (denseAt J app) p rd ok
  apply ((Often.include_one (T.tcode U q)).and ((Often.include_one (Tag.plan v)).and
    (Often.include_one (Tag.factor u)))).mono
  rintro S ⟨i,j,x⟩
  exact ⟨q,i,k,f,r,t,l,⟨v,u,j,x,g,a,d,eq,e⟩,m,n⟩

def Family (g : Gate (F H M) U) (S : Set (Tag A L U)) :=
  {j : Plan A L × DenseFamily A L U //
    plan j.1 ∈ S ∧ dense j.2 ∈ S ∧ Applicable g j.1 j.2}

def query (J : Bridge T g b) (S : Set (Tag A L U)) (j : Family g S) :=
  request J S j.val.1 j.val.2

theorem family_count (cnt : S.Countable) : Countable (Family g S) := by
  have p := cnt.preimage (f := plan) (fun _ _ e => Tag.plan.inj e)
  have d := cnt.preimage (f := dense) (fun _ _ e => Tag.dense.inj e)
  unfold Family
  refine Set.Countable.to_subtype (s := {j : Plan A L × DenseFamily A L U |
    plan j.1 ∈ S ∧ dense j.2 ∈ S ∧ Applicable g j.1 j.2}) ?_
  apply (p.prod d).mono
  exact fun _ m => ⟨m.1,m.2.1⟩

theorem responses :
    Often fun S : Set (Tag A L U) => ∀ j : Family g S, ∀ p ∈ T.Inside S, ∀ h,
      Request.Ready p.tree b h → Request.Legal p.tree h →
      ∃ q ∈ T.Inside S, q ≤ p ∧ Exact p.tree q.tree ∧ Seal.Meets (query J S j) p h q := by
  have h : Often fun S : Set (Tag A L U) =>
      ∀ w, plan w ∈ S → ∀ d, dense d ∈ S → Applicable g w d →
      ∀ p ∈ T.Inside S, ∀ h, Request.Ready p.tree b h → Request.Legal p.tree h →
      ∃ q ∈ T.Inside S, q ≤ p ∧ Exact p.tree q.tree ∧ Seal.Meets (request J S w d) p h q := by
    apply indexed plan (fun _ _ e => Tag.plan.inj e)
    intro w
    apply indexed dense (fun _ _ e => Tag.dense.inj e)
    intro D
    by_cases app : Applicable g w D
    · suffices Often fun S : Set (Tag A L U) =>
          ∀ p ∈ T.Inside S, ∀ h, Request.Ready p.tree b h → Request.Legal p.tree h →
          ∃ q ∈ T.Inside S, q ≤ p ∧ Exact p.tree q.tree ∧ Seal.Meets (request J S w D) p h q by
        exact this.mono (fun _ a _ => a)
      apply indexed (T.tcode U) (T.tcode_inj U)
      intro p
      let W := {h | Request.Ready p.tree b h ∧ Request.Legal p.tree h}
      have cnt : W.Countable := (Request.few p.tree b).mono fun _ k => k.1
      let _ := cnt.to_subtype
      exact (Often.count (fun h : W => closedResponse J w D app p h h.property.1 h.property.2)).mono
        (fun _ a h c u => a ⟨h,c,u⟩)
    exact Often.all (fun _ _ a => (app a).elim)
  exact h.mono fun _ k j => k _ j.property.1 _ j.property.2.1 j.property.2.2

theorem hull (G : Geometry (F H M)) (C : AntichainChoice U) :
    Often fun S : Set (Tag A L U) => ∀ _ : Standard G C S,
      ∃ δ, Seal.Hull (query J S) b (T.Inside S) δ := by
  let heights (_p : Prep X Y) :=
    (b.image Prod.fst) ×ˢ (Finset.univ : Finset Bool)
  have low : Often fun S : Set (Tag A L U) => ∀ p ∈ T.Inside S,
      ∀ i ∈ heights p, mark (F H M) U (p.tree i).len ∈ S := by
    apply indexed (T.tcode U) (T.tcode_inj U)
    intro p
    exact (Often.include_set ((heights p).countable_toSet.image
      (fun i => mark (F H M) U (p.tree i).len))).mono fun _ a i m => a (mem_image_of_mem _ m)
  have up : Often fun S : Set (Tag A L U) => ∀ p ∈ T.Inside S,
      ∀ j : Level, mark (F H M) U j ∈ S → ∃ q ∈ T.Inside S, q ≤ p ∧ Exact p.tree q.tree ∧
        ∀ i : X × Bool, i.1 ∈ b.image Prod.fst → j < (q.tree i).len := by
    apply indexed (T.tcode U) (T.tcode_inj U)
    intro p
    apply indexed (mark (F H M) U) (mark_inj _ _ _)
    intro j
    obtain ⟨q,l,z,a⟩ := p.grow (b.image Prod.fst) j
    exact (Often.include_one (T.tcode U q)).mono
      (fun _ m => ⟨q,m,l,z,fun i k => (a i k).2⟩)
  apply (low.and (up.and (responses J))).mono
  rintro S ⟨l,a,r⟩ std
  obtain ⟨δ,⟨⟨i,mi⟩,lim⟩,mem⟩ := std.trace
  have hd : Order.IsSuccLimit δ := by
    refine (Order.isSuccLimit_iff _).mpr ⟨fun h => mi.not_ge (h mi.le),?_⟩
    intro j h
    obtain ⟨k,u,v⟩ := lim _ h.1
    exact h.2 u v
  refine ⟨δ,std.count.preimage (T.tcode_inj U),hd,?_,?_,r⟩
  · intro p m j h
    exact (mem _).mp (l _ m _ (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))
  intro p m j h
  exact a _ m _ ((mem j).mpr h)

include J in
theorem start (G : Geometry (F H M)) (C : AntichainChoice U)
    (closed : Prep.Closed Y) : Starts g G C := by
  have decl : Often fun S : Set (Tag A L U) => Closed (knowDecor A L U) S :=
    ⟨_,fun _ _ h => h⟩
  have read : Often fun S : Set (Tag A L U) => ∀ p, plan p ∈ S → T.atOne p ∈ T.Inside S :=
    indexed plan (fun _ _ e => Tag.plan.inj e) (fun p => Often.include_one (T.tcode U (T.atOne p)))
  apply (decl.and (read.and (hull J G C))).mono
  rintro S ⟨dec,k,h⟩ std α pos p hp np
  obtain ⟨δ,r⟩ := h std
  let _ := family_count (g := g) std.count
  obtain ⟨a,l,result⟩ := r.seal closed _ (k p np)
  obtain ⟨v,hv,vp,mc,eq⟩ := add_master _ (H.persistent M) std.model std.small
    (fun _ _ => std.shape) hp (std.internal hp np)
  have al : a ≤ T.atOne v := by rw [atOne,eq]; exact l
  obtain ⟨hu,uv⟩ := T.install pos hv al
  have m := contains_mono _ uv mc
  refine ⟨T.put v a,hu,through_trans _ (H.persistent M) uv vp,m,?_⟩
  intro q hq qu D nD den s fit
  have active : H.active (objects S) 1 := by
    have z : H.active (objects S) (Order.succ 0) := H.active_succ std.zero
    simpa using z
  have mq := (qu 1 le_rfl).1 (m 1 pos active)
  obtain ⟨w,nw,hw,blank,cap,copy⟩ := restriction std dec hq mq
  let j : Family g S := ⟨(w,D),nw,nD,hw,blank,den⟩
  obtain ⟨_,_,tq,⟨z,t,nz,nt,hz,zw,d,rfl,rfl⟩,comp⟩ :=
    result (T.atOne q) ((T.down qu).trans_eq (T.at_put _ _)) _ (J.fits _ _ fit) j
  exact ⟨z,t,nz,nt,hz,d,T.attach std hq hz mq nz tq
    (fun _ hx e => (zw 1 le_rfl).1 (cap _ hx e))
    (fun _ _ hx e => (zw 1 le_rfl).2.1.1 (copy _ _ hx e)),J.compatible _ _ comp⟩


/-- The literal conditional product with any signed board. -/
def diagrams (T : Begin H M X Y) : Record (F H M) X Mark where
  seen p a := Seen (T.atOne p).tree a
  down l h := Seen.lower (T.down l).2 h

def identity (T : Begin H M X Y) (b : Finset (X × Bool)) :
    Bridge T (T.diagrams.read Mark.link b) b :=
  ⟨id,fun _ _ h => h,fun _ t h => ⟨t,h,rfl⟩,fun h => h,fun _ _ h => h⟩

def empty (T : Begin H M X Y) : Bridge T (trivialGate _) ∅ where
  pack _ := ⊤
  fits _ _ _ := by simp [Prep.Sees,Packet.pins,Packet.top_data]
  lift p t h := by
    have l : (⊤ : Board X) ≤ t := by
      intro a m
      exact (Finset.notMem_empty _ (h.1 (Packet.pin m))).elim
    exact ⟨(),trivial,l.antisymm le_top⟩
  mono _ := le_rfl
  compatible s t _ := ⟨(),by cases s;exact le_rfl,by cases t;exact le_rfl⟩

/-- The simultaneous induction with no separate initial hypothesis. -/
theorem induction {length : O} {clock : X → O} (closed : Prep.Closed Y)
    (step : ∀ i, 1 ≤ i → i < length → Base G i →
      (∀ R : Presentation _ i, Unused T.diagrams Mark.link clock R) →
        Advances T.diagrams Mark.link clock G i) :
    ∀ i, 1 ≤ i → i ≤ length → Base G i ∧
      ∀ R : Presentation _ i, Unused T.diagrams Mark.link clock R :=
  simultaneous (fun c => start T.empty G c closed)
    (fun b _ _ c => start (T.identity b) G c closed) step

end
end PaperII.HighSecond.Begin
