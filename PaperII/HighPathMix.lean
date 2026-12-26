import PaperII.HighPathExtension
import Moore.Often

/-!
# Assembling one-step names

First combine predense local choices of letters into a single letter.
Then reduce the one-letter extension property to lifting a master for
one fixed ground condition in the named order.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

open Moore.Iteration (readSet)
open Moore.Iteration.Skolem (Often)
variable {P X E : Type} [Preorder P] {H : Mix.System P X}

theorem combine (c : Mix.Coding H E) (T : Set P) (h : T.Pairwise Incompatible)
    (f : T → Option E) :
    ∃ a, ∀ t : T, c.order.le (t.val,a) (t.val,f t) := by
  let pick (x : X) (p : P) :=
    (∃ t : T, p ≤ t.val ∧ ((c.name (f t)).val x).atCond p) ∨
    ((∀ u ≤ p, ∀ t : T, ¬u ≤ t.val) ∧ x = H.top)
  have down (x) {p q} (l : q ≤ p) (k : pick x p) : pick x q := by
    rcases k with ⟨t,m,e⟩|⟨d,g⟩
    · exact .inl ⟨t,l.trans m,Value.down _ l e⟩
    exact .inr ⟨fun _ m => d _ (m.trans l),g⟩
  have one (p x y) (e : pick x p) (k : pick y p) : x = y := by
    rcases e with ⟨t,l,g⟩|⟨w,rfl⟩ <;> rcases k with ⟨s,m,v⟩|⟨b,rfl⟩
    · have u : t = s := Subtype.ext <| Classical.byContradiction fun ne =>
        h t.property s.property ne ⟨p,l,m⟩
      subst s
      exact (c.name _).single p x y g v
    · exact (b p le_rfl t l).elim
    · exact (w p le_rfl s m).elim
    exact rfl
  let val (x) := readSet {p | pick x p}
  have yes (x p) (g : pick x p) : (val x).atCond p :=
    fun q l => ⟨q,le_rfl,p,g,l⟩
  have unique (p x y) (g : (val x).atCond p) (e : (val y).atCond p) : x = y := by
    obtain ⟨q,k,u,m,d⟩ := g p le_rfl
    obtain ⟨r,s,w,v,l⟩ := e q k
    exact one r x y (down x (s.trans d) m) (down y l v)
  have all (p) : ∃ q ≤ p, ∃ x, (val x).atCond q := by
    by_cases h : ∃ u ≤ p, ∃ t : T, u ≤ t.val
    · obtain ⟨u,l,t,g⟩ := h
      obtain ⟨q,w,x,b⟩ := (c.name (f t)).total u
      exact ⟨q,w.trans l,x,yes _ _ (.inl ⟨t,w.trans g,b⟩)⟩
    push Not at h
    exact ⟨p,le_rfl,_,yes _ _ (.inr ⟨h,rfl⟩)⟩
  obtain ⟨a,ea⟩ := c.full ⟨val,unique,all⟩
  refine ⟨a,fun t => ⟨le_rfl,?_⟩⟩
  intro q l x y g k
  change ((c.name a).val x).atCond q at g
  rw [ea] at g
  cases unique q x y g (yes y _ (.inl ⟨t,l,k⟩))
  exact H.refl _ _

theorem mix (c : Mix.Coding H E) (p : P) (D : P → Option E → Prop)
    (down : ∀ {t u a b}, c.order.le (t,a) (u,b) → D u b → D t a)
    (dense : ∀ t ≤ p, ∃ u ≤ t, ∃ b, D u b) :
    ∃ a, ∀ t ≤ p, ∃ u ≤ t, D u a := by
  obtain ⟨T,s,h,m⟩ := antichain {u | ∃ b, D u b}
  choose f hf using (show ∀ t : T, ∃ b, D t.val b from fun t => s t.property)
  obtain ⟨a,k⟩ := combine c T h f
  refine ⟨a,?_⟩
  intro t l
  obtain ⟨u,g,b,e⟩ := dense t l
  obtain ⟨r,w,v,o,j⟩ := m u ⟨b,e⟩
  exact ⟨v,o.trans g,down (c.law.same j _) (down (k ⟨r,w⟩) (hf ⟨r,w⟩))⟩

def Generic {U : Type} (O : Preorder U) (A : Set U) (B : Set (Set U)) (p : U) :=
  ∀ D ∈ B, (∀ x, ∃ y ∈ D, O.le y x) → ∀ r, O.le r p →
    ∃ d ∈ A, d ∈ D ∧ ∃ t, O.le t r ∧ O.le t d

theorem Generic.below {U : Type} {O : Preorder U} {A : Set U} {B : Set (Set U)} {p q : U}
    (g : Generic O A B p) (l : O.le q p) : Generic O A B q :=
  fun _ k d _ m => g _ k d _ (O.le_trans _ _ _ m l)

inductive Tag (P Q : Type)
  | past : P → Tag P Q
  | before : Set P → Tag P Q
  | next : Q → Tag P Q
  | after : Set Q → Tag P Q

def LiftAt {P E : Type} (O : Preorder P) (F : Preorder (P × Option E))
    (U : Set (Tag P (P × Option E))) :=
  ∀ p, Generic O (Tag.past ⁻¹' U) (Tag.before ⁻¹' U) p →
    ∀ x, Tag.next x ∈ U → O.le p x.1 →
      ∃ a, F.le (p,a) x ∧ Generic F (Tag.next ⁻¹' U) (Tag.after ⁻¹' U) (p,a)

def Lift {P E : Type} (O : Preorder P) (F : Preorder (P × Option E)) :=
  Often (LiftAt O F)

abbrev Entry (L : Book θ) (i : Stage θ) := Tag (Past L i) (Next L i)

structure Linked (M : Set (Whole L)) (N : Set (Set (Whole L)))
    (i : Stage θ) (U : Set (Entry L i)) : Prop where
  cut : ∀ y ∈ M, Tag.past (y.cut i) ∈ U
  view : ∀ y ∈ M, Tag.next (y.view i) ∈ U
  pull : ∀ D, Tag.before D ∈ U → {p | p.cut i ∈ D} ∈ N
  push : ∀ D ∈ N, Tag.after ((fun y => y.view i) '' D) ∈ U
  witness : ∀ D ∈ N, ∀ x, Tag.next x ∈ U → (∃ y ∈ D, y.view i = x) →
    ∃ y ∈ M, y ∈ D ∧ y.view i = x

variable {M : Set (Whole L)} {N : Set (Set (Whole L))} {U : Set (Entry L i)}

theorem before_generic (l : Linked M N i U) (m : Master W (Iio i) M N p) :
    Generic (W.before i) (Tag.past ⁻¹' U) (Tag.before ⁻¹' U) (p.cut i) := by
  intro D k d r h
  have z : Dense W (Iio i) {p : Whole L | p.cut i ∈ D} := by
    intro t
    obtain ⟨y,b,g⟩ := d (t.cut i)
    exact ⟨y.send,by change y.send.cut i ∈ D; rwa [Plan.restore],of_cut (by rwa [Plan.restore])⟩
  obtain ⟨y,b,g,t,j,a⟩ := m _ (l.pull D k) z r.send (of_cut (by rwa [Plan.restore]))
  exact ⟨_,l.cut _ b,g,t.cut i,by simpa only [Plan.restore] using j.cut,a.cut⟩

theorem view_onto (x : Next L i) : ∃ y : Whole L, y.view i = x :=
  ⟨_,Plan.at_splice (Plan.blank L univ) x⟩

theorem after_master (l : Linked M N i U) (v : Law (W.before i) (W i))
    (m : Generic (W i) (Tag.next ⁻¹' U) (Tag.after ⁻¹' U) (p.view i)) :
    Master W (Iic i) M N p := by
  intro D k d r h
  have z (x : Next L i) : ∃ y ∈ (fun p => p.view i) '' D, (W i).le y x := by
    obtain ⟨t,rfl⟩ := view_onto x
    obtain ⟨y,b,g⟩ := d t
    exact ⟨_,mem_image_of_mem _ b,(at_step v).mp g⟩
  obtain ⟨x,b,g,t,j,a⟩ := m _ (l.push _ k) z (r.view i) ((at_step v).mp h)
  obtain ⟨y,o,u,rfl⟩ := l.witness _ k _ b g
  obtain ⟨w,rfl⟩ := view_onto t
  exact ⟨y,o,u,w,(at_step v).mpr j,(at_step v).mpr a⟩

theorem generic_of_dense (c : Mix.Coding H E)
    {A : Set (P × Option E)} {B : Set (Set (P × Option E))}
    (p : P) (a : Option E)
    (d : ∀ t ≤ p, ∃ u ≤ t, Generic c.order A B (u,a)) :
    Generic c.order A B (p,a) := by
  intro D k g r h
  obtain ⟨u,b,z⟩ := d _ h.1
  have l := c.law.same b r.2
  have y : c.order.le (u,r.2) (u,a) := ⟨le_rfl,fun _ o => h.2 _ (o.trans b)⟩
  obtain ⟨w,o,f,t,j,s⟩ := z _ k g _ y
  exact ⟨w,o,f,t,c.order.le_trans _ _ _ j l,s⟩

theorem adjoin {Y : Type} {G : @Mix.System (Past L i) Y (W.before i)}
    (c : @Mix.Coding _ _ (W.before i) G (L i))
    (e : W i = @Mix.Coding.order _ _ _ (W.before i) G c) (l : Linked M N i U) (step : LiftAt (W.before i) (W i) U) :
    Add W M N i := by
  intro x
  let _ := W.before i
  rw [e] at step
  have m := before_generic l x.master
  let D (u : Past L i) (b : Letter L i) :=
    Generic c.order (Tag.next ⁻¹' U) (Tag.after ⁻¹' U) (u,b) ∧
      ∃ y, x.tail.picks u.send y ∧ c.order.le (u,b) (y.view i)
  have down : ∀ {t u a b}, c.order.le (t,a) (u,b) → D u b → D t a := by
    rintro t u a b h ⟨g,y,k,r⟩
    exact ⟨g.below h,y,x.tail.down (of_cut (by rw [Plan.restore,Plan.restore]; exact h.1)) k,
      c.order.le_trans _ _ _ h r⟩
  have dense (t : Past L i) (j : t ≤ x.cond.cut i) : ∃ u ≤ t, ∃ b, D u b := by
    obtain ⟨u,k,y,s⟩ := x.tail.total t.send (of_cut (by rwa [Plan.restore]))
    have o := k.cut
    rw [Plan.restore] at o
    obtain ⟨b,r,g⟩ := step _ (m.below (o.trans j)) _ (l.view _ (x.tail.known s))
      (x.tail.below s).cut
    exact ⟨_,o,b,g,y,x.tail.down (of_cut (by rw [Plan.restore])) s,r⟩
  obtain ⟨a,w⟩ := mix c (x.cond.cut i) D (fun j r => down j r) dense
  obtain ⟨q,f⟩ := view_onto (L := L) (i := i) (x.cond.cut i,a)
  have u : q.cut i = x.cond.cut i := congrArg Prod.fst f
  have v : Law (W.before i) (W i) := by rw [e]; exact c.law
  refine ⟨q,?_,after_master l v ?_,?_⟩
  · intro j k
    have b := congrArg (fun y : Past L i => y.val j) u.symm
    simpa only [Plan.cut,ite_eq_left (show j < i from k)] using b
  · rw [f,e]
    exact generic_of_dense c _ _ fun t h => by
      obtain ⟨r,s,g,_⟩ := w _ h
      exact ⟨r,s,g⟩
  intro t y j k
  have a' := (at_step v).mp j
  rw [e,f] at a'
  apply (at_step v).mpr
  rw [e]
  refine ⟨(x.tail.below k).cut,?_⟩
  intro r h z b g n
  apply Value.regular
  intro s o
  have st := o.trans h
  obtain ⟨u,d,_,y',i',m'⟩ := w s (st.trans a'.1)
  have eq := x.tail.single i' (x.tail.down
    (of_cut (by rw [Plan.restore]; exact d.trans st)) k)
  subst y'
  have lt : c.order.le (u,t.val i) (u,a) :=
    ⟨le_rfl,fun _ l => a'.2 _ (l.trans (d.trans st))⟩
  have cmp := c.order.le_trans _ _ _ lt m'
  exact ⟨u,d,cmp.2 u le_rfl z b (Value.down _ (d.trans o) g) (Value.down _ (d.trans o) n)⟩

end
end PaperII.HighPath
