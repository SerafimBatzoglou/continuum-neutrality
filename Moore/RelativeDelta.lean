import Moore.RelativeBase

/-!
A delta system for possible labels. Disjointness of petals is only
needed on pairs that could occur together.
-/
namespace Moore.Relative
open Set
open Continuum (Compatible)
open scoped Classical
noncomputable section

variable {Q I X L : Type} [Preorder Q] {q : I → Q} {l : I → L} {b : Q}

abbrev Has (A : I → Finset X) (r : Finset X) := {i | r ⊆ A i}

theorem core (A : I → Finset X) (size : ∃ n, ∀ i, (A i).card ≤ n) (big : Big q l b) :
    ∃ (r : Finset X) (s : Q), s ≤ b ∧
      Big (fun i : Has A r => q i) (fun i => l i) s ∧
      ∀ x ∉ r, ∀ t ≤ s, ∃ u ≤ t,
        (live (fun i : {i : Has A r | x ∈ A i} => q i.val)
          (fun i => l i.val) u).Countable := by
  let G (n : ℕ) := ∃ (r : Finset X), r.card = n ∧ ∃ s ≤ b,
    Big (fun i : Has A r => q i) (fun i => l i) s
  have g0 : G 0 := by
    refine ⟨∅,rfl,b,le_rfl,?_⟩
    intro s sb cnt
    apply big s sb (cnt.mono ?_)
    rintro _ ⟨i,h,rfl⟩
    exact ⟨⟨i,Finset.empty_subset _⟩,h,rfl⟩
  obtain ⟨n,bound⟩ := size
  have le : ∀ m, G m → m ≤ n := by
    rintro _ ⟨r,rfl,s,_,g⟩
    obtain ⟨i,_⟩ := g.one
    exact (Finset.card_le_card i.property).trans (bound _)
  obtain ⟨r,hr,s,sb,g⟩ := Nat.findGreatest_spec (Nat.zero_le n) g0
  refine ⟨r,s,sb,g,?_⟩
  intro x hx t ts
  by_contra! bad
  have gx : G (r.card + 1) := by
    refine ⟨insert x r,Finset.card_insert_of_notMem hx,t,ts.trans sb,?_⟩
    intro u ut cnt
    apply bad u ut (cnt.mono ?_)
    rintro _ ⟨i,c,rfl⟩
    exact ⟨⟨i.val.val,Finset.insert_subset_iff.mpr ⟨i.property,i.val.property⟩⟩,c,rfl⟩
  exact Nat.not_succ_le_self _ ((Nat.le_findGreatest (le _ gx) gx).trans_eq hr.symm)

variable [DecidableEq X]

theorem petals (h : Cover Q) (A : I → Finset X) (r : Finset X) (big : Big q l b)
    (rare : ∀ x ∉ r, ∀ t ≤ b, ∃ u ≤ t,
        (live (fun i : {i | x ∈ A i} => q i) (fun i => l i) u).Countable) :
    ∃ (J : Type) (f : J → I) (p : J → Q),
      (∀ j, p j ≤ q (f j)) ∧ Big p (l ∘ f) b ∧
      (∀ i j, Compatible (p i) (p j) → l (f i) = l (f j) → i = j) ∧
      ∀ i j, i ≠ j → Compatible (p i) (p j) → A (f i) ∩ A (f j) ⊆ r := by
  let clash (i j : I) := l i = l j ∨ ∃ x ∉ r, x ∈ A i ∧ x ∈ A j
  obtain ⟨T,ok,hit⟩ := select q clash (by
    rintro i j (e|⟨x,hx,hi,hj⟩)
    · exact Or.inl e.symm
    exact Or.inr ⟨x,hx,hj,hi⟩) (fun _ => Or.inl rfl)
  let f := fun i : T => i.val.val.2
  let p := fun i : T => i.val.val.1
  refine ⟨T,f,p,fun i => i.val.property,?_,fun i j c e => Subtype.ext
    (ok _ i.property _ j.property c (Or.inl e)),?_⟩
  · intro s sb small
    have short : ¬Big p id s := fun g =>
      h.relabel g (l ∘ f) (fun i j c e => Subtype.ext
        (ok _ i.property _ j.property c (Or.inl e))) s le_rfl small
    unfold Big at short
    push Not at short
    obtain ⟨t,ts,cnt⟩ := short
    let B := ⋃ j ∈ live p id t, (↑(A (f j) \ r) : Set X)
    have count : B.Countable := cnt.biUnion fun j _ => (A (f j) \ r).countable_toSet
    let _ := count.to_subtype
    obtain ⟨u,us,c⟩ := h.collect (q := q) (l := l) (b := t)
      (fun x : B => {i | x.val ∈ A i}) (by
        intro x v vt
        obtain ⟨j,_,m⟩ := mem_iUnion₂.mp x.property
        exact rare _ (Finset.mem_sdiff.mp m).2 v (vt.trans (ts.trans sb)))
    apply big u (us.trans (ts.trans sb)) ((small.union c).mono ?_)
    rintro _ ⟨i,⟨v,vu,vi⟩,rfl⟩
    obtain ⟨j,hj,co,d⟩ := hit i v vi
    let k : T := ⟨j,hj⟩
    have comp : Compatible t (p k) := weaken co (vu.trans us) le_rfl
    rcases d with eq|⟨x,nx,xi,xj⟩
    · exact Or.inl ⟨k,weaken comp ts le_rfl,eq.symm⟩
    have mem : x ∈ B :=
      mem_iUnion₂.mpr ⟨k,⟨k,comp,rfl⟩,Finset.mem_sdiff.mpr ⟨xj,nx⟩⟩
    exact Or.inr ⟨i,⟨⟨v,vu,vi⟩,⟨x,mem⟩,xi⟩,rfl⟩
  intro i j ne c x m
  by_contra n
  exact ne (Subtype.ext (ok _ i.property _ j.property c
    (Or.inr ⟨x,n,Finset.mem_inter.mp m⟩)))

theorem delta (h : Cover Q) (A : I → Finset X) (big : Big q l b) :
    ∃ (J : Type) (f : J → I) (p : J → Q) (s : Q) (r : Finset X),
      (∀ j, p j ≤ q (f j)) ∧ Big p (l ∘ f) s ∧
      (∀ i j, Compatible (p i) (p j) → l (f i) = l (f j) → i = j) ∧
      (∀ j, r ⊆ A (f j)) ∧
      ∀ i j, i ≠ j → Compatible (p i) (p j) → A (f i) ∩ A (f j) ⊆ r := by
  obtain ⟨n,t,_,gt⟩ := h.thin (fun i => (A i).card) big
  let V := {i | (A i).card = n}
  let B := fun i : V => A i
  obtain ⟨r,s,_,g,rare⟩ := core B ⟨n,fun i => (show (A i).card = n from i.property).le⟩ gt
  obtain ⟨J,f,p,le,big',inj,disj⟩ := petals h (fun i : Has B r => B i) r g rare
  exact ⟨J,fun i => (f i).val.val,p,s,r,le,big',inj,fun i => (f i).property,disj⟩

theorem avoid (h : Cover Q) (A : I → Finset X) (r : Finset X)
    (delta : ∀ i j, i ≠ j → Compatible (q i) (q j) → A i ∩ A j ⊆ r)
    (B : Set X) (cnt : B.Countable) (b : Q) :
    ∃ s ≤ b, ∃ H : Set I, H.Countable ∧ ∀ i ∉ H, Compatible s (q i) →
      ∀ x ∈ A i, x ∉ r → x ∉ B := by
  let _ := cnt.to_subtype
  let V := fun x : B => {i | x.val ∈ A i ∧ x.val ∉ r}
  obtain ⟨s,sb,c⟩ := h.collect V (q := q) (l := id) (b := b) (by
    intro x t _
    by_cases e : ∃ i ∈ V x, Compatible t (q i)
    · obtain ⟨i,m,u,ut,ui⟩ := e
      refine ⟨u,ut,(countable_singleton i).mono ?_⟩
      rintro _ ⟨j,⟨v,vu,vj⟩,rfl⟩
      exact by_contra fun d => m.2 (delta j i d ⟨v,vj,vu.trans ui⟩
        (Finset.mem_inter.mpr ⟨j.property.1,m.1⟩))
    refine ⟨t,le_rfl,countable_empty.mono ?_⟩
    rintro _ ⟨j,k,_⟩
    exact (e ⟨j,j.property,k⟩).elim)
  exact ⟨s,sb,_,c,fun i n co x m y z => n ⟨i,⟨co,⟨x,z⟩,m,y⟩,rfl⟩⟩

variable {P : Type} [Preorder P]

theorem RCC.large_cone (cc : RCC Q P) (p : I → P) (big : Big q l b) :
    ∃ d : Q × P, d.1 ≤ b ∧ Big (fun i => (q i,p i)) l d := by
  let m := fun i => (q i,p i)
  let D := {x : Q × P | x.1 ≤ b ∧ (live m l x).Countable}
  obtain ⟨T,sub,anti,hit⟩ := Continuum.antichain D
  have no : ¬Big (fun i : T => i.val.1) id b := by
    intro g
    obtain ⟨i,j,ne,⟨u,ui,uj⟩,⟨v,vi,vj⟩⟩ := cc _ _ (fun i : T => i.val.2) g
    exact anti i.property j.property (fun e => ne (Subtype.ext e)) ⟨(u,v),⟨ui,vi⟩,⟨uj,vj⟩⟩
  unfold Big at no
  push Not at no
  obtain ⟨s,sb,cnt⟩ := no
  by_contra bad
  apply big s sb
  apply (cnt.biUnion (fun i _ => (sub i.property).2)).mono
  rintro _ ⟨i,⟨r,rs,ri⟩,rfl⟩
  have neg : ¬Big m l (r,p i) := fun yes => bad ⟨_,rs.trans sb,yes⟩
  unfold Big at neg
  push Not at neg
  obtain ⟨z,le,small⟩ := neg
  obtain ⟨t,ht,a,az,at'⟩ := hit z ⟨le.1.trans (rs.trans sb),small⟩
  exact mem_iUnion₂.mpr ⟨⟨t,ht⟩,⟨⟨t,ht⟩,⟨a.1,az.1.trans (le.1.trans rs),at'.1⟩,rfl⟩,
    i,⟨a,at',az.trans (le.trans ⟨ri,le_rfl⟩)⟩,rfl⟩

end
end Moore.Relative
