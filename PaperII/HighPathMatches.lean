import PaperII.HighPathAnswer

/-!
# Internally represented positive replies

Names for the dense answers are chosen before the prefix master
condition. Genericity of that master turns a safe cone for a finite
guard into an internal representative of a full response.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

namespace Strand
open Neutral.Long
variable {d : Demand P K}
    {i j δ : I} {Z : Set c.ToType} {t r : P}

variable {A B : Rel P c} {x y : Path d}

variable {e w : Duo d} {D : Set (Duo d)} {z : c.ToType} {g : Finset c.ToType}

variable (d)
abbrev Tags := Tag P (Duo d)
abbrev Space := Tags d ⊕ c.ToType
variable {d}

def Prefix (m : Set (Tags d)) (p : P) :=
  Generic (inferInstance : Preorder P) (Tag.past ⁻¹' m) (Tag.before ⁻¹' m) p

def Positive (e : Duo d) (D : Set (Duo d)) (z : c.ToType)
    (m : Set (Tags d)) (Y : Set c.ToType) :=
  Shape Y → (K.dom Y).mu.Nonempty → ∀ p, Prefix m p → ∀ t ≤ p, t ≤ e.1 →
    ∀ n, ∃ r ≤ t, ∃ w : Duo d, Tag.next w ∈ m ∧ w ∈ D ∧ r ≤ w.1 ∧
      Growth e.2 w.2 r z Y n

theorem positive (e : Duo d) (z : c.ToType) (h : Dense D)
    (proper : PhiTree.Proper P) (size : #P < Order.cof a.ToType) :
    Often fun m : Set (Space d) => Positive e D z (Sum.inl ⁻¹' m) (Sum.inr ⁻¹' m) := by
  obtain ⟨B⟩ := board h e z
  obtain ⟨S⟩ := guides K B.field size
  let cp : P → Space d := Sum.inl ∘ Tag.past
  let ds : Set P → Space d := Sum.inl ∘ Tag.before
  let pt : c.ToType → Space d := Sum.inr
  have ic : Function.Injective cp := fun _ _ h => Tag.past.inj (Sum.inl.inj h)
  have ip : Function.Injective pt := fun _ _ h => Sum.inr.inj h
  have a := active (ds := ds) ic ip S proper size
  have r (g : Finset c.ToType) : Often fun m =>
      ds (B.dense g) ∈ m ∧ ∀ u, cp u ∈ m → (∃ q ∈ B.anti g, u ≤ q) →
          ∃ q, ∃ l : q ∈ B.anti g, u ≤ q ∧ Sum.inl (Tag.next (B.ans g q l).response) ∈ m := by
    apply (Often.include_one _).and
    apply visit ic
    intro u
    by_cases v : ∃ q ∈ B.anti g, u ≤ q
    · obtain ⟨q,l,w⟩ := v
      exact (Often.include_one _).mono fun _ k _ => ⟨q,l,w,k⟩
    exact Often.all fun _ _ f => (v f).elim
  refine (a.and (Field.finite_visit ip r)).mono ?_
  rintro m ⟨v,k⟩ y ne p g t l b n
  have act := v p g
  obtain ⟨q,j,F,o,u⟩ := respond act y ne d n l
  obtain ⟨i,w⟩ := k F o
  obtain ⟨r,a,f,s,x,c⟩ := g _ i (B.high F) q (j.trans l)
  obtain ⟨v,m',e',z'⟩ := w r a
    (f.resolve_left fun bad => bad ⟨s,c,x.trans (j.trans b)⟩)
  let A := B.ans F v m'
  have sv := c.trans e'
  have sq := x.trans j
  have sub : A.lastNode ⊆ B.field.see F p :=
    fun _ v => ⟨_,m',⟨s,sq.trans l,sv⟩,v⟩
  exact ⟨s,sq,A.response,z',A.meets,sv.trans A.below,
    B.grows sv (sub.trans (act.closed F o)) (fun Z i y z =>
      Value.down _ x (u Z i y (z.trans (B.field.down F q s x))))⟩

structure Ready (m : Set (Tags d)) (Y : Set c.ToType) : Prop where
  small : m.Countable
  shape : Shape Y
  ne : (K.dom Y).mu.Nonempty
  start : Tag.after univ ∈ m
  positive : ∀ e, Tag.next e ∈ m → ∀ D, Tag.after D ∈ m → Dense D →
    ∀ z ∈ Y, Positive e D z m Y

theorem ready (d : Demand P K) (proper : PhiTree.Proper P) (size : #P < Order.cof a.ToType) :
    Often fun m : Set (Tags d) => ∃ Y, Ready m Y := by
  let incl : Tags d → Space d := Sum.inl
  let pt : c.ToType → Space d := Sum.inr
  have ic : Function.Injective incl := fun _ _ h => Sum.inl.inj h
  have ip : Function.Injective pt := fun _ _ h => Sum.inr.inj h
  apply descend ic
  let f : Duo d → Space d := incl ∘ Tag.next
  let u : Set (Duo d) → Space d := incl ∘ Tag.after
  have fj : Function.Injective f := fun _ _ h => Tag.next.inj (ic h)
  have uj : Function.Injective u := fun _ _ h => Tag.after.inj (ic h)
  have k := visit fj fun e => visit uj fun D => visit ip fun z =>
    (show Often fun m => Dense D → Positive e D z (incl ⁻¹' m) (pt ⁻¹' m) from by
      by_cases l : Dense D
      · exact (positive e z l proper size).mono fun _ h _ => h
      exact Often.all fun _ _ y => (l y).elim)
  have v := trace _ (ip.comp (up_mono K.mu.le).injective) Moore.Syntax.firstLimit
  have g := Often.all (P := fun m : Set (Space d) => m.Countable) fun _ h => h
  refine (g.and ((Often.include_one (u univ)).and (k.and v))).mono ?_
  rintro m ⟨s,t,o,ν,h,_,w⟩
  have j : Game.up K.mu.le ⁻¹' (pt ⁻¹' m) = Iio ν := w
  have ne : (K.dom (pt ⁻¹' m)).mu.Nonempty :=
    ⟨_,show Moore.Syntax.firstLimit ∈ Game.up K.mu.le ⁻¹' (pt ⁻¹' m) by rw [j]; exact h⟩
  exact ⟨pt ⁻¹' m,s.preimage ic,⟨s.preimage ip,(mu_eq K.mu.le j).1⟩,ne,t,
    fun e a D b g z l => o e a D b z l g⟩

variable {m : Set (Tags d)} {E : Set (Duo d)}

theorem Ready.next (a : Ready m Y) (g : Prefix m p) (s : (block d).Shows m E p x)
    (k : Tag.after D ∈ m) (h : Dense D) (z : c.ToType) (l' : z ∈ Y) (n : ℕ) :
    ∃ y, (block d).Shows m D p y ∧ ∀ t ≤ p, ∃ r ≤ t, Growth x y r z Y n := by
  let R (t) (y) := Growth x y t z Y n ∧ ∃ w : Duo d, Tag.next w ∈ m ∧ w ∈ D ∧
    (block d).order.le (t,y) w ∧ (block d).order.le (t,w.2) (t,y)
  have down (t u : P) (b c : Path d) (l : u ≤ t)
      (e : (block d).order.le (u,b) (u,c)) (f : (block d).order.le (u,c) (u,b))
      (h : R t b) : R u c := by
    obtain ⟨v,w,o,j,k,r⟩ := h
    have self : Ext x.node x.node u := fun _ _ _ _ => id
    exact ⟨v.move l self self f.2 e.2,w,o,j,
      ⟨l.trans k.1,f.2.chain (k.2.lower l)⟩,⟨le_rfl,(r.2.lower l).chain e.2⟩⟩
  have pick (t) (l : t ≤ p) : ∃ r ≤ t, ∃ y, R r y := by
    obtain ⟨v,j,e,u,_,b,f⟩ := s t l
    obtain ⟨r,o,w,i,d',v',a'⟩ := a.positive e u D k h z l' a.shape a.ne
      p g v (j.trans l) b.1 n
    have self : Ext w.2.node w.2.node r := fun _ _ _ _ => id
    exact ⟨r,o.trans j,w.2,a'.move le_rfl (b.2.lower o) (f.2.lower o) self self,
      w,i,d',(block d).same v' _,(block d).order.le_refl _⟩
  obtain ⟨y,e⟩ := (block d).choose_dense p R down pick
  exact ⟨y,fun t k => by
    obtain ⟨r,l,_,v⟩ := e t k
    exact ⟨r,l,v⟩,fun t k => by
    obtain ⟨r,l,v,_⟩ := e t k
    exact ⟨r,l,v⟩⟩

theorem good (d : Demand P K) (proper : PhiTree.Proper P) (size : #P < Order.cof a.ToType) :
    (block d).Good := by
  apply (ready d proper size).mono
  rintro m ⟨Y,a⟩ p g y h l
  let A := block d
  have first : A.Shows m univ p y.2 :=
    fun t j => ⟨t,le_rfl,y,h,trivial,A.same (j.trans l) _,A.order.le_refl _⟩
  let S := {D : Set (Duo d) | Tag.after D ∈ m ∧ Dense D}
  have small : S.Countable :=
    (a.small.preimage (show Function.Injective Tag.after from fun _ _ => Tag.after.inj)).mono
      (fun _ k => k.1)
  obtain ⟨D,e⟩ := small.exists_eq_range ⟨univ,a.start,fun z => ⟨z,trivial,A.order.le_refl _⟩⟩
  have yes (n) : D n ∈ S := by rw [e]; exact mem_range_self _
  obtain ⟨i,s⟩ := a.ne
  obtain ⟨Z,e'⟩ := a.shape.small.exists_eq_range ⟨Game.up K.mu.le i,s⟩
  have each (n) : Z n ∈ Y := by rw [e']; exact mem_range_self _
  let E : ℕ → Set (Duo d) := fun n => Nat.casesOn n univ D
  let U (n) := {x // A.Shows m (E n) p x}
  have step (n) (x : U n) : ∃ b : U (n+1),
      ∀ t ≤ p, ∃ r ≤ t, Growth x.val b.val r (Z n) Y n := by
    obtain ⟨b,v,t⟩ := a.next g x.property (yes n).1 (yes n).2 _ (each n) n
    exact ⟨⟨b,v⟩,t⟩
  choose f hf using step
  let Xs : ∀ n, U n := Nat.rec ⟨y.2,first⟩ f
  have w : Walk (fun n => (Xs n).val) p Y := by
    refine ⟨fun n => ⟨_,hf n (Xs n)⟩,?_⟩
    intro z b
    obtain ⟨n,rfl⟩ := mem_range.mp (show z ∈ range Z by rw [← e']; exact b)
    exact ⟨n,hf n (Xs n)⟩
  obtain ⟨b,u⟩ := w.fuse a.shape
  refine ⟨(p,b),rfl,⟨l,u 0⟩,?_⟩
  intro T z g r i
  obtain ⟨n,rfl⟩ := mem_range.mp (show T ∈ range D by rw [← e]; exact ⟨z,g⟩)
  obtain ⟨v,j,w,k,o,a',_⟩ := (Xs (n+1)).property _ i.1
  exact ⟨w,k,o,(v,r.2),A.same j _,
    ⟨a'.1,((i.2.lower j).chain ((u (n+1)).lower (j.trans i.1))).chain a'.2⟩⟩

end Strand
end NamedGame

end
end PaperII.HighPath
