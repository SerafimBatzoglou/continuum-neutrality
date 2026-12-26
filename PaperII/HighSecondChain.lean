import PaperII.HighSecondTransfer

/-! # Relative chain condition for the unused diagrams

A dense request either misses the listed pairs altogether or strengthens
one. Reflection bounds all possible labels below a master. Finite
compatible diagrams can be joined without changing the preparation.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Traces Set
open Moore.Relative (Big live)
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : O} {R : Presentation F i} {G : Geometry F}
  {C : AntichainChoice U} {S : Set (Tag A L U)} {g : Gate F U}

def Joins (g : Gate F U) : Prop :=
  ∀ p x y, g.fit p x → g.fit p y → Continuum.Compatible x y →
    ∃ z, z ≤ x ∧ z ≤ y ∧ g.fit p z

def Chain (g : Gate F U) (R : Presentation F i) : Prop :=
  ∀ {I Y : Type} (q : I → Cond _ R) (l : I → Y) (d : I → U),
    (∀ j, g.fit (q j).plan (d j)) → ∀ {b}, Big q l b →
      ∃ j k, l j ≠ l k ∧ Continuum.Compatible (q j) (q k) ∧ Continuum.Compatible (d j) (d k)

theorem Holds.chain (h : Holds g G C i) (R : Presentation F i)
    (pos : 1 ≤ i) (joins : Joins g) : Chain g R := by
  intro I Y q l d valid b big
  by_contra! sep
  let hit (r : Plan A L) (t : U) (j : I) := Through F i r (q j).plan ∧ t ≤ d j
  let E (r : Plan A L) (t : U) :=
    g.fit r t ∧ ((∃ j, hit r t j) ∨ ¬∃ w : Cond F R, ∃ z j,
      Through F i w.plan r ∧ z ≤ t ∧ g.fit w.plan z ∧ hit w.plan z j)
  have den : Regional g i E := by
    intro r hr t e
    by_cases v : ∃ w : Cond F R, ∃ z j, Through F i w.plan r ∧
        z ≤ t ∧ g.fit w.plan z ∧ hit w.plan z j
    · obtain ⟨w,z,j,a,b,c,e⟩ := v
      exact ⟨w.plan,z,w.good,a,b,c,c,Or.inl ⟨j,e⟩⟩
    exact ⟨r,t,hr,through_self F i r,le_rfl,e,e,Or.inr v⟩
  obtain ⟨extra,master⟩ := h
  obtain ⟨S,H⟩ := prepare G C extra i b.plan {Tag.dense E} (countable_singleton _)
    (fun (_ : Unit) _ _ (_ : Unit) => False) (fun _ => Tag.plan b.plan)
  obtain ⟨r,hr,lb,_,m⟩ := master S H.std.count H.auxiliary H.std H.stage _ b.good H.known
  obtain ⟨p,rfl⟩ := R.cover hr
  let P := {r | Tag.plan r ∈ S}
  let T := {t | Tag.factor t ∈ S}
  have cp : P.Countable :=
    H.std.count.preimage (f := Tag.plan) (fun _ _ e => Tag.plan.inj e)
  have ct : T.Countable :=
    H.std.count.preimage (f := Tag.factor) (fun _ _ e => Tag.factor.inj e)
  let J := {x ∈ P ×ˢ T | ∃ j, hit x.1 x.2 j}
  have cj : J.Countable := (cp.prod ct).mono fun _ e => e.1
  choose f k using fun x : J => x.property.2
  let _ := cj.to_subtype
  apply big p lb
  apply (countable_range (l ∘ f)).mono
  rintro _ ⟨j,⟨u,up,uj⟩,rfl⟩
  have fu := g.down (through_shrink F pos uj) (valid j)
  obtain ⟨v,t,nv,nt,_,ev,⟨x,hx,xu,xv⟩,z,zd,zt⟩ := m _ u.good up E
    (H.params (mem_singleton _)) den _ fu
  obtain ⟨w,rfl⟩ := R.cover hx
  have wj : w ≤ q j := through_trans F R.persistent xu uj
  have ft : g.fit w.plan t → ∃ a, hit v t a := by
    intro fit
    obtain ⟨s,sd,st,fs⟩ := joins _ _ _ (g.down (through_shrink F pos xu) fu) fit ⟨z,zd,zt⟩
    exact ev.2.resolve_right fun no => no ⟨w,s,j,xv,st,fs,wj,sd⟩
  have has : ∃ a, hit v t a := by
    exact ft (g.down (through_shrink F pos xv) ev.1)
  let a : J := ⟨(v,t),⟨nv,nt⟩,has⟩
  refine ⟨a,?_⟩
  by_contra ne
  exact sep (f a) j ne ⟨w,through_trans F R.persistent xv (k a).1,wj⟩ ⟨z,zt.trans (k a).2,zd⟩


/-- An antichain selector, allowing witnesses from a larger universe.
Only their pair of finite labels enters the chain condition. -/
theorem sparseSelector {X : Type*} {Z : Type} [Preorder Z] (code : X → Z)
    (ok : Cond F R → X → Prop)
    (lower : ∀ p q, q ≤ p → ∀ x, ok p x → ok q x)
    (pair : ∀ {I : Type} (q : I → Cond F R) (x : I → X), (∀ i, ok (q i) (x i)) →
      ∀ {b}, Big q id b →
      ∃ j k, j ≠ k ∧ Continuum.Compatible (q j) (q k) ∧
        Continuum.Compatible (code (x j)) (code (x k))) :
    ∃ D : Sparse R X, (∀ p, ∀ x ∈ D.output p, ok p x) ∧
      ∀ p x, ok p x → ∃ q ≤ p, ∃ y ∈ D.output q, Continuum.Compatible (code x) (code y) := by
  let I := {u : Cond F R × Z // ∃ x, ok u.1 x ∧ code x = u.2}
  let q (u : I) := u.val.1
  choose f hit eq using fun u : I => u.property
  obtain ⟨T,anti,meet⟩ := Relative.select q (fun i j => Continuum.Compatible i.val.2 j.val.2)
    (fun h => Relative.symm h) (fun i => ⟨_,le_rfl,le_rfl⟩)
  let a (t : T) := t.val.val.1
  let b (t : T) := t.val.val.2
  let w (t : T) := f (b t)
  have h (t : T) : ok (a t) (w t) := lower _ _ t.val.property _ (hit _)
  let D : Sparse R X := {
    output p := w '' {t | p ≤ a t}
    down l := image_mono (fun _ m => l.trans m)
    localCount := by
      intro p
      have small : ¬Big a id p := by
        intro big
        obtain ⟨t,u,n,c,m⟩ := pair a w h big
        rw [show w = f ∘ b from rfl,Function.comp_apply,Function.comp_apply,eq,eq] at m
        exact n (Subtype.ext (anti _ t.property _ u.property c m))
      unfold Big at small
      push Not at small
      obtain ⟨z,l,c⟩ := small
      refine ⟨z,l,(c.image w).mono ?_⟩
      rintro _ ⟨v,vz,t,k,rfl⟩
      exact ⟨t,⟨t,⟨v,vz,k⟩,rfl⟩,rfl⟩ }
  refine ⟨D,?_,?_⟩
  · rintro p _ ⟨t,k,rfl⟩
    exact lower _ _ k _ (h t)
  intro p x m
  obtain ⟨u,y,⟨z,l,r⟩,c⟩ := meet ⟨(p,code x),x,m,rfl⟩ p le_rfl
  refine ⟨z,l,w ⟨u,y⟩,⟨⟨u,y⟩,r,rfl⟩,?_⟩
  unfold w
  rw [eq]
  exact c

end
end PaperII.HighSecond
