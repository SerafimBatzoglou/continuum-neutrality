import PaperII.CHSecondRequests

/-! # Advancing internal conditions under sparse prescriptions -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}
def Knows (A : Set P) (B : Set Part) (a : Node T) := a.base ∈ A ∧ a.data ∈ B

structure Inside (T : Task P) (δ : I) where
  bases : Set P
  small : bases.Countable
  parts : Set Part
  low : ∀ t ∈ parts, t.top < δ
  demands : Set (Set P)
  dense : ℕ → Set (Node T)
  asks : ∀ n, Dense (dense n)
  request : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ,
    {p | demand a β (dense n) p} ∈ demands
  bound : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ, ∀ p ∈ bases,
    (∃ ν, Bounded a β (dense n) p ν) → ∃ ν < δ, Bounded a β (dense n) p ν
  witness : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ, ∀ p ∈ bases,
    ∀ ν < δ, ∀ u : Pattern, (∀ x ∈ u, x.1 < ν) →
      (∃ b, Goal a β (dense n) u b ∧ p ≤ b.base ∧ b.data.top < ν) →
      ∃ b, Knows bases parts b ∧ Goal a β (dense n) u b ∧ p ≤ b.base ∧ b.data.top < ν

structure Generic (M : Inside T δ) (G : Set P) : Prop where
  sub : G ⊆ M.bases
  directed : DirectedOn (· ≥ ·) G
  up : ∀ p ∈ G, ∀ q ∈ M.bases, p ≤ q → q ∈ G
  hits : ∀ D ∈ M.demands, Dense D → ∃ p ∈ G, p ∈ D

variable {M : Inside T δ} {G : Set P} {D : Set I} {w : Writer}

def Live (M : Inside T δ) (G : Set P) (D : Set I) (w : Writer) (a : Node T) :=
  a.base ∈ G ∧ a.data ∈ M.parts ∧ Honors D w a.data

theorem advance (tot : Total P) (g : Generic M G) (sp : Sparse δ D)
    {a : Node T} (o : Live M G D w a) (n : ℕ) {β : I} (lt : β < δ) {p : P} (hg : p ∈ G) :
    ∃ b ≤ a, Live M G D w b ∧ b ∈ M.dense n ∧ β < b.data.top ∧ b.base ≤ p := by
  obtain ⟨t,m,l,k⟩ := g.directed _ o.1 p hg
  let y : Node T := ⟨t,a.data,Value.down _ l a.yes⟩
  have hy : Knows M.bases M.parts y := ⟨g.sub m,o.2.1⟩
  obtain ⟨v,hv,pass⟩ := g.hits _ (M.request y hy n β lt) (demand_dense y β _ tot (M.asks n))
  obtain ⟨s,_,sv,st⟩ := g.directed v hv t m
  obtain ⟨ν,low,_,bound⟩ := M.bound y hy n β lt v (g.sub hv)
    (pass.resolve_left (fun bad => bad ⟨s,sv,st⟩))
  let F := D ∩ Iio ν
  have f : F.Finite := (sp.2 _ low).subset fun _ i => ⟨i.1,(mem_Iio.mp i.2).le⟩
  obtain ⟨u,e,r⟩ := graph F f w
  have pu : ∀ x ∈ u, x.1 < ν := by
    intro x a
    have : x.1 ∈ F := e ▸ mem_image_of_mem Prod.fst (show x ∈ (u : Set _) from a)
    exact this.2
  obtain ⟨b,mb,⟨by',inD,high,ok⟩,vb,hb⟩ :=
    M.witness y hy n β lt v (g.sub hv) ν low u pu (bound u pu)
  have le : b ≤ a := ⟨by'.1.trans l,by'.2⟩
  refine ⟨b,le,⟨g.up v hv _ mb.1 vb,mb.2,?_⟩,inD,high,by'.1.trans k⟩
  intro i hi ib
  rcases lt_or_ge i a.data.top with il|il
  · exact (le.2.2 _ il).trans (o.2.2 _ hi il)
  have m : i ∈ F := ⟨hi,ib.trans hb⟩
  exact (ok i (e.symm ▸ m) il).2.trans (r i m)



variable {a : Node T}
structure Lift (M : Inside T δ) (G : Set P) (a : Node T) (H : Set (Node T)) : Prop where
  inside : ∀ x ∈ H, Knows M.bases M.parts x
  start : a ∈ H
  directed : DirectedOn (· ≥ ·) H
  up : ∀ x ∈ H, ∀ y, Knows M.bases M.parts y → x ≤ y → y ∈ H
  hit : ∀ n, ∃ y ∈ H, y ∈ M.dense n
  proj : Node.base '' H = G

structure UnionOf (δ : I) (H : Set (Node T)) (f : Writer) : Prop where
  below : ∀ y ∈ H, part δ f ≤ y.data
  high : ∀ i < δ, ∃ y ∈ H, i < y.data.top

theorem build (tot : Total P) (g : Generic M G) (sp : Sparse δ D)
    (blank : part (Check.index 0) (fun _ => piece (fun _ => false) 0) ∈ M.parts)
    (o : Live M G D w a) (base : Ladder δ) :
    ∃ H, Lift M G a H ∧ ∃ f : Writer, UnionOf δ H f ∧ ∀ i ∈ D, f i = w i := by
  obtain ⟨p,e⟩ := (M.small.mono g.sub).exists_eq_range ⟨_,o.1⟩
  have hg (n) : p n ∈ G := e.symm ▸ mem_range_self _
  let A := {b : Node T // Live M G D w b}
  have step (n : ℕ) (x : A) : ∃ y : A, y.val ≤ x.val ∧
      y.val ∈ M.dense n ∧ base.seq n < y.val.data.top ∧ y.val.base ≤ p n := by
    obtain ⟨y,l,s,t⟩ := advance tot g sp x.property n (base.low n) (hg n)
    exact ⟨⟨y,s⟩,l,t⟩
  choose next spec using step
  let v (n : ℕ) := Nat.rec (motive := fun _ => A) ⟨a,o⟩ next n
  let b (n : ℕ) := (v n).val
  have go (n) : b (n+1) ≤ b n ∧ b (n+1) ∈ M.dense n ∧
      base.seq n < (b (n+1)).data.top ∧ (b (n+1)).base ≤ p n := spec n (v n)
  have anti : Antitone b := antitone_nat_of_succ_le (fun n => (go n).1)
  let H := {x | Knows M.bases M.parts x ∧ ∃ n, b n ≤ x}
  have member (n) : b n ∈ H :=
    ⟨⟨g.sub (v n).property.1,(v n).property.2.1⟩,n,le_rfl⟩
  have dir : DirectedOn (· ≥ ·) H := by
    rintro x ⟨_,i,l⟩ y ⟨_,j,k⟩
    exact ⟨_,member (max i j),(anti (le_max_left ..)).trans l,(anti (le_max_right ..)).trans k⟩
  have projection : Node.base '' H = G := by
    ext u
    constructor
    · rintro ⟨x,⟨m,i,h⟩,rfl⟩
      exact g.up _ (v i).property.1 _ m.1 h.1
    intro uG
    obtain ⟨n,rfl⟩ := mem_range.mp (e ▸ uG)
    -- Projection is cofinal in G. Use the blank fragment for equality.
    let z := Check.index 0
    have low (j : I) : z ≤ j := by
      apply Ordinal.ToType.mk.symm.le_iff_le.mp
      change (Check.index 0).toOrd.val ≤ j.toOrd.val
      rw [Check.index_val (Ordinal.omega_pos _)]
      exact bot_le
    let t := part z (fun _ => piece (fun _ => false) 0)
    have ok : (T.valid t).atCond (p n) := T.zero _
    refine ⟨⟨p n,t,ok⟩,⟨⟨g.sub uG,blank⟩,n+1,(go n).2.2.2,low _,?_⟩,rfl⟩
    exact fun i h => ((low _).not_gt h).elim
  have high (i) (l : i < δ) : ∃ n, i < (b n).data.top := by
    obtain ⟨n,s⟩ := base.high i l
    exact ⟨n+1,s.trans (go n).2.2.1⟩
  let f : Writer := fun i =>
    if h : i < δ then (b (high i h).choose).data.words i else w i
  have extendsAll (y) (m : y ∈ H) (i) (l : i < y.data.top) : f i = y.data.words i := by
    have k := l.trans (M.low _ m.1.2)
    obtain ⟨x,_,d,r⟩ := dir _ (member (high i k).choose) y m
    simp only [f,dite_eq_left k]
    exact (d.2.2 i (high i k).choose_spec).symm.trans (r.2.2 i l)
  refine ⟨H,⟨fun _ m => m.1,member 0,dir,?_,
    fun n => ⟨_,member (n+1),(go n).2.1⟩,projection⟩,f,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,n,l⟩ _ m k
    exact ⟨m,n,l.trans k⟩
  · intro y m
    have l := M.low _ m.1.2
    exact ⟨l.le,fun i k => (read_part _ _ (k.trans l)).trans (extendsAll _ m _ k)⟩
  · intro i l
    obtain ⟨n,k⟩ := high i l
    exact ⟨_,member n,k⟩
  intro i m
  obtain ⟨n,k⟩ := high i (sp.1 m)
  exact (extendsAll _ (member n) _ k).trans ((v n).property.2.2 i m k)


/-- Choose one sparse prescription before receiving a master condition.
The property G is typically a family of tower master tests. -/
def Task.SparseAt (T : Task P) (δ : I) (G : P → Prop) :=
  ∀ η < δ, ∃ D : Set I, ∃ w : Writer, Sparse δ D ∧ (∀ i ∈ D, η ≤ i) ∧
    ∀ f : Writer, (∀ i ∈ D, f i = w i) → ∀ r : P, G r → (T.test δ f).atCond r

theorem grow (tot : Total P) (g : Generic M G) (blank : zeroPart ∈ M.parts)
    (a₀ : a.base ∈ G) (a₁ : a.data ∈ M.parts) (h : AtLimit δ)
    {B : P → Prop} (prescribe : T.SparseAt δ B) :
    ∃ H, Lift M G a H ∧ ∃ t : Part, t.top = δ ∧
      ∀ r, (∀ p ∈ G, r ≤ p) → B r →
        (T.valid t).atCond r ∧ ∀ x ∈ H, (r ≤ x.base ∧ t ≤ x.data) := by
  obtain ⟨D,w,sp,k,b⟩ := prescribe _ (M.low _ a₁)
  obtain ⟨C,v⟩ := ladder_exists
  have o : Live M G D w a := ⟨a₀,a₁,fun i m l => (l.not_ge (k i m)).elim⟩
  obtain ⟨H,l,f,u,e⟩ := build tot g sp blank o (points C v h)
  refine ⟨H,l,part δ f,rfl,?_⟩
  intro r lb m
  have le (x) (k : x ∈ H) : r ≤ x.base :=
    lb _ (l.proj ▸ (mem_image_of_mem Node.base k : x.base ∈ Node.base '' H))
  refine ⟨(T.valid_at ..).mpr ?_,fun x i => ⟨le x i,u.below x i⟩⟩
  intro i d hi
  change i ≤ δ at d
  rcases d.eq_or_lt with rfl|lt
  · exact T.stable _ hi f _ ∅ finite_empty (fun _ l _ => read_part _ _ l) r (b f e r m)
  obtain ⟨x,xH,ix⟩ := u.high i lt
  exact T.stable _ hi x.data.words _ ∅ finite_empty (fun j a _ =>
    (u.below x xH).2 _ (a.trans ix)) r
    (Value.down _ (le x xH) ((T.valid_at ..).mp x.yes _ ix.le hi))


end
end PaperII.CHSecond
