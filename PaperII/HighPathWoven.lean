import PaperII.HighPathStrand

/-!
# The comparison and mixture laws of the compact block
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

theorem mix {J : Type} (u : J → P) (h : ∀ i j, Compatible (u i) (u j) → i = j)
    (F : J → Path d) : ∃ x : Path d, ∀ i, Ext x.node (F i).node (u i) ∧
      Ext (F i).node x.node (u i) := by
  let A : Rel P c := fun p j X => ∃ i, p ≤ u i ∧ (F i).node p j X
  have inc (i : J) : Ext A (F i).node (u i) := fun _ g _ _ b => ⟨_,g,b⟩
  have dec (i : J) : Ext (F i).node A (u i) := by
    rintro p l j X ⟨t,g,a⟩
    cases h i t ⟨p,l,g⟩
    exact a
  have sp : Spine K A := by
    constructor
    · rintro _ _ _ _ l ⟨i,g,t⟩
      exact ⟨i,l.trans g,(F i).laws.down l t⟩
    · rintro _ _ _ _ ⟨i,g,t⟩ e
      exact (F i).laws.one t (dec i _ g _ _ e)
    · rintro _ _ _ ⟨i,_,t⟩
      exact (F i).laws.shape t
    · rintro _ _ _ _ _ ⟨i,g,t⟩ e
      exact (F i).laws.strict t (dec i _ g _ _ e)
    rintro _ _ _ ⟨i,g,t⟩ j l
    obtain ⟨q,k,X,b⟩ := (F i).laws.fill t j l
    exact ⟨q,k,X,i,k.trans g,b⟩
  have l : Core d A := by
    refine ⟨sp,?_,?_⟩
    · rintro _ _ _ ⟨i,g,t⟩ m x e
      obtain ⟨q,k,j,o,X,b,a⟩ := (F i).laws.cont t m x e
      exact ⟨q,k,j,o,X,⟨i,k.trans g,b⟩,a⟩
    rintro _ _ _ ⟨i,g,t⟩ m n
    exact sp.inherit (F i).laws ((inc i).lower g) t m n
  have v (p : P) : ∃ q ≤ p, Ends A q := by
    by_cases y : ∃ t ≤ p, ∃ i, t ≤ u i
    · obtain ⟨t,a,i,k⟩ := y
      obtain ⟨q,g,b|⟨j,X,z⟩⟩ := (F i).ends t
      · exact ⟨_,g.trans a,.inl fun _ d j Y e =>
          b _ d j Y (dec i _ (d.trans (g.trans k)) _ _ e)⟩
      exact ⟨_,g.trans a,.inr ⟨j,X,⟨i,g.trans k,z.atIndex⟩,fun _ d j Y e =>
        z.bound _ d j Y (dec i _ (d.trans (g.trans k)) _ _ e)⟩⟩
    refine ⟨p,le_rfl,.inl ?_⟩
    rintro q a j X ⟨i,b,_⟩
    exact y ⟨q,a,i,b⟩
  refine ⟨close l v,fun i => ⟨(l.inc _).chain (inc i),?_⟩⟩
  intro p g j X x
  apply (F i).regular
  intro q a
  obtain ⟨r,k,b⟩ := x q a
  exact ⟨r,k,dec _ _ (k.trans (a.trans g)) _ _ b⟩

variable (d)

abbrev ord : Preorder (P × Path d) where
  le x y := x.1 ≤ y.1 ∧ Ext x.2.node y.2.node x.1
  le_refl _ := ⟨le_rfl,fun _ _ _ _ => id⟩
  le_trans _ _ _ u v := ⟨u.1.trans v.1,u.2.chain (v.2.lower u.1)⟩

def blank : Path d where
  node := fun _ _ _ => False
  laws := {
    down := fun _ => id
    one := fun h => h.elim
    shape := fun h => h.elim
    strict := fun h => h.elim
    fill := fun h => h.elim
    cont := fun h => h.elim
    tail := fun h => h.elim }
  ends p := ⟨p,le_rfl,.inl fun _ _ _ _ => id⟩
  regular h := (h _ le_rfl).elim fun _ k => k.2

def block : Block P (Path d) where
  order := ord d
  top := blank d
  high _ _ := ⟨le_rfl,fun _ _ _ _ f => f.elim⟩
  base l := l.1
  same l _ := ⟨l,fun _ _ _ _ => id⟩
  restrict l := ⟨le_rfl,l.2⟩
  regular := by
    intro p x y h
    refine ⟨le_rfl,?_⟩
    intro q a i X e
    apply x.regular
    intro t k
    obtain ⟨r,g,l⟩ := h t (k.trans a)
    exact ⟨r,g,l.2 r le_rfl _ _ (y.laws.down (g.trans k) e)⟩
  choose := by
    intro J u h F
    obtain ⟨x,v⟩ := mix u h F
    exact ⟨x,fun i => ⟨⟨le_rfl,(v i).1⟩,⟨le_rfl,(v i).2⟩⟩⟩

theorem size {ρ : Neutral.Long.K} (r : Weak.Room ρ) (v : #P < ρ) (e : c.card < ρ) :
    #(Path d) < ρ := by
  let f (x : Path d) (p : P) (i : I) := {X | x.node p i X}
  have ic : Function.Injective f := by
    rintro ⟨A,_⟩ ⟨B,_⟩ h
    have e : A = B := by
      funext p i
      exact congrArg Set.Mem (congrFun (congrFun h p) i)
    cases e
    rfl
  have s : #c.ToType < ρ := by rwa [mk_toType]
  have b := r.arrow v (r.arrow (Branches.level_card.trans_lt r.high) (r.sets (r.sets s)))
  exact lt_of_le_of_lt (mk_le_of_injective ic) b


end Strand
end NamedGame

end
end PaperII.HighPath
