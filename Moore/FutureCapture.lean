import Moore.FutureName

/-!
An arbitrary positive name for a subset need not be an antichain name.
One explicit dense set per name suffices to localize any actual
antichain to a sound relation on a cone.
-/
namespace Moore.Iteration.Future
open Traces Set
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {i : O} {U : Type} [Preorder U]
  {w : W} {ground : Set (Set (Plan A L))}
  {old : Set (Relation A L U)}

def denotation (F : Language A L W B) (i : O) (w : W) (M : Relation A L U) : Set U :=
  {x | ∃ p, Member F i w p ∧ (p,x) ∈ M}

def localName (F : Language A L W B) (i : O) (M : Relation A L U) (q : Plan A L) :
    Relation A L U :=
  {v | Good F i v.1 ∧ Through F i v.1 q ∧
    ∃ t, Good F i t ∧ Through F i v.1 t ∧ (t,v.2) ∈ M}

def antichainCases (F : Language A L W B) (i : O) (M : Relation A L U) :=
  {q | Sound F i (localName F i M q) ∨
    ∃ x y, x ≠ y ∧ Continuum.Compatible x y ∧
      (q,x) ∈ localName F i M q ∧ (q,y) ∈ localName F i M q}

theorem antichainCases_dense (hF : Persistent F) (M : Relation A L U) :
    DenseOne F i (antichainCases F i M) := by
  intro q hq
  by_cases yes : Sound F i (localName F i M q)
  · exact ⟨q,hq,through_self F i _,Or.inl yes⟩
  by_contra bad
  apply yes
  refine ⟨fun _ _ m => m.1,?_⟩
  rintro p x ⟨_,pq,t,ht,pt,m⟩ r y ⟨_,_,s,hs,rs,n⟩ ⟨a,ha,ap,ar⟩ c
  by_contra ne
  exact bad ⟨a,ha,through_trans _ hF ap pq,Or.inr ⟨x,y,ne,c,
    ⟨ha,through_self _ _ _,t,ht,through_trans _ hF ap pt,m⟩,
    ⟨ha,through_self _ _ _,s,hs,through_trans _ hF ar rs,n⟩⟩⟩

omit [Preorder U] in
theorem localName_value (hF : Persistent F) (filter : PrefixFilter F i w)
    (M : Relation A L U) {q : Plan A L} (hq : Member F i w q) :
    denotation F i w (localName F i M q) = denotation F i w M := by
  ext x
  constructor
  · rintro ⟨p,hp,_,_,t,ht,pt,m⟩
    exact ⟨t,⟨ht,admits_succ F hF pt hp.2⟩,m⟩
  · rintro ⟨t,ht,m⟩
    obtain ⟨p,hp,pq,pt⟩ := filter.directed q t hq ht
    exact ⟨p,hp,hp.1,pq,t,ht.1,pt,m⟩

def cones (F : Language A L W B) (i : O) (old : Set (Relation A L U)) :=
  {R | ∃ M ∈ old, ∃ q, Good F i q ∧ R = localName F i M q}

structure Captured (F : Language A L W B) (i : O) (w : W)
    (ground : Set (Set (Plan A L))) (old : Set (Relation A L U)) : Prop where
  names : ∀ s : Set U, s.Pairwise Continuum.Incompatible →
    ∃ M ∈ old, s = denotation F i w M
  decisions : ∀ M ∈ old, antichainCases F i M ∈ ground
  counts : ∀ R ∈ cones F i old, Sound F i R → counted F i R ∈ ground

theorem Captured.covered (c : Captured F i w ground old) (hF : Persistent F)
    (filter : PrefixFilter F i w) (gen : Meets F i w ground) :
    Covered F i w ground (cones F i old) := by
  intro s anti
  obtain ⟨M,m,eq⟩ := c.names s anti
  obtain ⟨q,hq,d⟩ := gen _ (c.decisions M m) (antichainCases_dense hF M)
  have read : s = denotation F i w (localName F i M q) :=
    eq.trans (localName_value hF filter M hq).symm
  have mem : localName F i M q ∈ cones F i old := ⟨M,m,q,hq.1,rfl⟩
  rw [read] at anti ⊢
  rcases d with ok|⟨x,y,ne,comp,hx,hy⟩
  · exact ⟨_,mem,ok,c.counts _ mem ok,fun _ h => h⟩
  exact (anti ⟨q,hq,hx⟩ ⟨q,hq,hy⟩ ne comp).elim

variable {T : Template} {S Idx : Type} {C : Mixed.Block.Table T Idx S}
  {time : S → O} {books : Records C A L}

theorem name_from_capture (hF : Persistent F) (filter : PrefixFilter F i w)
    (gen : Meets F i w ground)
    (capture : ∀ U, U.Unused time i → Captured F i w ground (books U)) :
    Named C time F i w ground (fun U => cones F i (books U)) :=
  fun U hu => (capture U hu).covered hF filter gen

end
end Moore.Iteration.Future
