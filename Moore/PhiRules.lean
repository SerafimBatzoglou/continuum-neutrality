import Moore.PhiDescent

/-!
# Recursive choice of the specializing terms

Rules at a stage use the strict prefix only. Equal strict prefixes give
isomorphic condition types, preserving the Boolean reading of every raw
list. The test for using a coloring step includes a check that the list
actually describes a tree. A failed check gives an empty step.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS Moore.Fiber
open Set Cardinal
open Continuum (Value CCC)

variable {I : Type} [LinearOrder I] {D E : Plan I Label} {i : I}

abbrev Task (I : Type) := Word I Label Field
abbrev Prior (D : Plan I Label) (i : I) := Cond D (Iio i)

def Agree (D E : Plan I Label) (i : I) := ∀ j < i, D.terms j = E.terms j

theorem Agree.symm (a : Agree D E i) : Agree E D i := fun j h => (a j h).symm

def changePlan (a : Agree D E i) (p : Prior D i) : Prior E i where
  graph := p.graph
  fin := p.fin
  dom := p.dom
  valid := by
    intro j x y u v
    unfold Grants
    rw [← a j (p.dom _ u)]
    exact p.valid _ _ _ u v

theorem Agree.onto (a : Agree D E i) : Function.Surjective (changePlan a) :=
  fun q => ⟨changePlan a.symm q,Cond.ext rfl⟩

theorem Agree.project (a : Agree D E i) : Project (changePlan a) where
  mono _ _ l := l
  lift _ q l := ⟨changePlan a.symm q,l,Cond.ext rfl⟩

theorem Agree.factors (a : Agree D E i) (w : Task I) :
    Factors (readWord D (Iio i) w) (readWord E (Iio i) w) (changePlan a) where
  project := a.project
  values _ _ := by
    constructor
    · intro h q l
      obtain ⟨s,u,m⟩ := h (changePlan a.symm q) l
      exact ⟨changePlan a s,u,m⟩
    · intro h q l
      obtain ⟨s,u,m⟩ := h (changePlan a q) l
      exact ⟨changePlan a.symm s,u,m⟩

theorem Agree.ccc (a : Agree D E i) (cc : CCC (Prior E i)) : CCC (Prior D i) := by
  apply ccc_of_pair
  intro J un p
  obtain ⟨j,k,ne,s,u,v⟩ := ccc_pair cc (changePlan a ∘ p)
  exact ⟨j,k,ne,changePlan a.symm s,u,v⟩

theorem Agree.square (a : Agree D E i) (cc : CCC (Prior E i)) :
    CCC (Double (changePlan a)) := by
  apply ccc_of_pair
  intro J un p
  have same (j : J) : (p j).val.1 = (p j).val.2 := Cond.ext (congrArg (fun s : Prior E i => s.graph) (p j).property)
  obtain ⟨j,k,ne,s,u,v⟩ := ccc_pair (a.ccc cc) (fun j => (p j).val.1)
  exact ⟨j,k,ne,⟨(s,s),rfl⟩,⟨u,(same j) ▸ u⟩,⟨v,(same k) ▸ v⟩⟩

def Handles (D : Plan I Label) (i : I) (w : Task I) : Prop :=
  ∀ h : TreeLaw (readWord D (Iio i) w), ∃ L, Complete (readWord D (Iio i) w) L ∧
    (residual h L).GrantsFor (Allow D (Iio i) i)

def Idle (i : I) : Rules Label i where
  terms _ _ := ∅
  before := by simp
  nice := by simp

theorem idle_step (h : D.terms i = (Idle i).terms) : LocalStep D (Iio i) i := by
  left
  apply countable_empty.mono
  rintro x ⟨p,⟨t,ht,_⟩,_⟩
  rw [h] at ht
  exact ht.elim

theorem legal_down {P : Type} [Preorder P] {R : NamedTree P Node}
    {p q : P} {x y : Label} (l : q ≤ p) (u : R.Legal p x y) : R.Legal q x y :=
  ⟨R.active_down l u.1,R.active_down l u.2.1,fun r h => u.2.2 r (h.trans l)⟩

theorem legal_symm {P : Type} [Preorder P] {R : NamedTree P Node}
    {p : P} {x y : Label} (u : R.Legal p x y) : R.Legal p y x := by
  refine ⟨u.2.1,u.1,?_⟩
  rintro q l (⟨e,n⟩|⟨n,e,h⟩)
  · exact u.2.2 q l (Or.inl ⟨e.symm,n.symm⟩)
  · exact u.2.2 q l (Or.inr ⟨n.symm,e.symm,h.symm⟩)

theorem legal_change {T : Input (Prior D i)} {U : Input (Prior E i)}
    {h : TreeLaw T} {g : TreeLaw U} {L : Listing (Prior E i)} (a : Agree D E i)
    (f : Factors T U (changePlan a)) (p : Prior D i) (x y : Label) :
    (residual h (fun j => L j ∘ changePlan a)).Legal p x y ↔
      (residual g L).Legal (changePlan a p) x y := by
  have liveEq (z : Node) : Survives T (fun j => L j ∘ changePlan a) p z ↔
      Survives U L (changePlan a p) z := by
    constructor
    · rintro ⟨live,t⟩
      refine ⟨f.live.mp live,?_⟩
      intro j m q l w
      obtain ⟨r,u,eq⟩ := a.project.lift _ _ l
      apply t j m r u
      exact show L j (changePlan a r) z by rw [eq]; exact w
    · exact fun s => ⟨f.live.mpr s.1,fun j m q l => s.2 j m _ (a.project.mono l)⟩
  have clash (r : Prior D i) :
      (residual h (fun j => L j ∘ changePlan a)).Clash r x y ↔
      (residual g L).Clash (changePlan a r) x y := by
    simp only [NamedTree.Clash,residual,f.rel]
  constructor
  · rintro ⟨s,t,k⟩
    refine ⟨(liveEq _).mp s,(liveEq _).mp t,?_⟩
    intro q l u
    obtain ⟨r,v,eq⟩ := a.project.lift _ _ l
    rw [← eq] at u
    exact k _ v ((clash _).mpr u)
  · rintro ⟨s,t,k⟩
    exact ⟨(liveEq _).mpr s,(liveEq _).mpr t,
      fun r l u => k _ (a.project.mono l) ((clash _).mp u)⟩

/-- The chosen rules work in every continuation of the current prefix. -/
theorem specializing_terms [WellFoundedLT I] (small : SmallForcingBound)
    (nice : Nice E) (i : I) (prev : ∀ j < i, LocalStep E (Iio j) j) (w : Task I) :
    ∃ r : Rules Label i, ∀ D : Plan I Label, Agree D E i → D.terms i = r.terms →
      LocalStep D (Iio i) i ∧ Handles D i w := by
  classical
  have steps : ∀ j ∈ Iio i, LocalStep E (Iio i ∩ Iio j) j := by
    intro j hj
    rw [inter_eq_right.mpr (fun _ h => lt_trans h hj)]
    exact prev j hj
  have cc := (local_quotient_powers (closed_empty E) (closed_below E i)
    (empty_subset _) steps).ccc
  let U := readWord E (Iio i) w
  by_cases ok : TreeLaw U
  · obtain ⟨L,list,_⟩ := prefix_bound small nice (closed_below E i) steps U ok
    let R := residual ok L
    obtain ⟨r,hr⟩ := choose_rules E i cc R.Legal (fun l h => legal_down l h)
    refine ⟨r,?_⟩
    intro D a eq
    have f := a.factors w
    let T := readWord D (Iio i) w
    have h : TreeLaw T := (a.symm.factors w).tree a.symm.onto ok
    let W : Listing (Prior D i) := fun j => L j ∘ changePlan a
    have full : Complete T W := f.lift_complete ok (a.square cc) list
    have g : (residual h W).GrantsFor (Allow D (Iio i) i) := by
      constructor
      · exact fun l m => ⟨m.1.mono l,m.2.mono l⟩
      · exact fun m => m.symm
      · intro p x y m
        apply (legal_change (h := h) (g := ok) (L := L) a f p x y).mpr
        apply (hr x y).1
        rw [← eq]
        exact m.1
      · intro p x y m
        have u := (legal_change (h := h) (g := ok) (L := L) a f p x y).mp m
        obtain ⟨q,l,t,ht,sub⟩ := (hr x y).2 _ u
        obtain ⟨s,v,z,hz,inc⟩ := (hr y x).2 _ (legal_symm (legal_down l u))
        refine ⟨changePlan a.symm s,v.trans l,?_⟩
        unfold Allow Grants
        rw [eq]
        exact ⟨⟨t,ht,sub.trans v⟩,z,hz,inc⟩
    exact ⟨Or.inr ⟨_,g,full.residual_small h (a.ccc cc)⟩,fun _ => ⟨W,full,g⟩⟩
  · exact ⟨Idle i,fun _ a eq => ⟨idle_step eq,fun h => (ok ((a.factors w).tree a.onto h)).elim⟩⟩

/-- The coding of Cohen entries uses a fresh copy of ℕ in the node labels. -/
theorem has_digits : Nonempty (ℕ ↪ Node) := by
  obtain ⟨f⟩ := (le_def _ _).mp (mk_nat.le.trans (aleph0_lt_aleph_one.le.trans level_card.ge))
  exact ⟨⟨fun n => (f n,f n),fun _ _ e => f.injective (congrArg Prod.fst e)⟩⟩

noncomputable def digit : ℕ ↪ Node := Classical.choice has_digits

def Bit (x : Label) := x.1 ∈ range digit ∧ x.2 < 2
def Coexist (x y : Label) := Bit x ∧ Bit y ∧ (x.1 = y.1 → x.2 = y.2)

def cohen (i : I) : Rules Label i where
  terms x y := {g | g = ∅ ∧ Coexist x y}
  before := by
    rintro x y _ ⟨rfl,_⟩
    exact fun _ h => h.elim
  nice := by
    intro x y
    exact ⟨(countable_singleton _).mono (fun _ h => h.1),fun _ h => h.1.symm ▸ finite_empty⟩

theorem cohen_step (h : D.terms i = (cohen i).terms) : LocalStep D (Iio i) i := by
  left
  apply ((countable_range digit).prod (countable_univ (α := ℕ))).mono
  rintro x ⟨p,⟨g,hg,_⟩,_⟩
  rw [h] at hg
  exact ⟨hg.2.1.1,mem_univ _⟩

def Responds (D : Plan I Label) (i : I) (job : Option (Task I)) :=
  LocalStep D (Iio i) i ∧
    (job = none → D.terms i = (cohen i).terms) ∧
    ∀ w, job = some w → Handles D i w

def past (i : I) (r : ∀ j : I, j < i → Rules Label j) : Plan I Label :=
  assemble (fun j => if h : j < i then r j h else Idle j)

/-- Transfinite recursion supplying all local steps and the required
response at every scheduled coordinate. -/
theorem run [WellFoundedLT I] (small : SmallForcingBound) (book : I → Option (Task I)) :
    ∃ D : Plan I Label, Nice D ∧ ∀ i, Responds D i (book i) := by
  classical
  have pick (i : I) (r : ∀ j : I, j < i → Rules Label j) :
      ∃ s : Rules Label i, (∀ j < i, LocalStep (past i r) (Iio j) j) →
        ∀ D : Plan I Label, Agree D (past i r) i → D.terms i = s.terms → Responds D i (book i) := by
    by_cases prev : ∀ j < i, LocalStep (past i r) (Iio j) j
    · cases book i with
      | none =>
        exact ⟨cohen i,fun _ _ _ eq => ⟨cohen_step eq,fun _ => eq,by simp⟩⟩
      | some w =>
        have nice : Nice (past i r) := assembled_nice _
        obtain ⟨s,hs⟩ := specializing_terms small nice i prev w
        refine ⟨s,?_⟩
        intro _ D a e
        exact ⟨(hs D a e).1,by simp,fun z hz => Option.some.inj hz ▸ (hs D a e).2⟩
    · exact ⟨Idle i,fun h => (prev h).elim⟩
  choose next valid using pick
  let r := wellFounded_lt.fix (C := fun i : I => Rules Label i) next
  have eq (i : I) : r i = next i (fun j _ => r j) := WellFounded.fix_eq _ _ _
  have pastEq (i : I) : Agree (assemble r) (past i (fun j _ => r j)) i := by
    intro j l
    simp only [assemble,past,dite_eq_left l]
  have result (i : I) : ∀ D : Plan I Label, (∀ j ≤ i, D.terms j = (r j).terms) →
      Responds D i (book i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro D all
      have prev : ∀ j < i, LocalStep (past i (fun j _ => r j)) (Iio j) j :=
        fun j h => (ih j h _ (fun k l => (pastEq i k (l.trans_lt h)).symm)).1
      apply valid i (fun j _ => r j) prev D
      · exact fun j l => (all j l.le).trans (pastEq i j l)
      · exact (all i le_rfl).trans (congrArg Rules.terms (eq i))
  exact ⟨assemble r,assembled_nice _,fun i => result i _ (fun _ _ => rfl)⟩

end Moore.PhiTree
