import PaperII.HighCompactBudget
import PaperII.HighCompactLift
import PaperII.HighPathStream

/-! # Simultaneously bounding ladder entries and cofinality deadlines -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter Neutral
open scoped Classical
noncomputable section
variable {P X Z : Type} [Preorder P] (t : Local.Traces P)
namespace Envelope

open HighPath HighPath.NamedGame Moore Moore.Reading Moore.PsiBool Moore.Branches
open Neutral.Compact Ordinal
open Menu (Column)
open Sample (toMu idx limit_idx)

def group (s : Finset Column) : Column := (s.biUnion Prod.fst,s.sup Prod.snd)

theorem groupName (m : Mix.Name P (Finset Column)) :
    ∃ n : Mix.Name P Column, ∀ p x, (n.val x).atCond p →
      ∃ q ≤ p, ∃ s, (m.val s).atCond q ∧ group s = x := by
  apply Sample.name
  · intro p
    obtain ⟨q,l,s,e⟩ := m.total p
    exact ⟨q,l,_,s,e,rfl⟩
  rintro p q _ l ⟨s,a,rfl⟩
  exact ⟨s,Value.down _ l a,rfl⟩

variable {C : Moore.Iteration.Table (Cond P X)} (h : Moore.Iteration.Ladder C)
    (W : ℕ → Value P)

def entry (i : I) (k : ℕ) := (Sample.chosen h i k).choose

def book : Menu.Book P where
  col i m k := (groupName (row t (entry h i) m k).picks).choose
  bit _ k := Sample.bit (W k)

theorem tracks {η : Ordinal.{0}} (v : ValidIndex η) (p : Cond P X) :
    ∃ q ≤ p, ∃ m, Sample.Tracks (back Cond.proj (book t h W)) C η m q := by
  let i := Check.index η
  have j : Order.IsSuccLimit i.toOrd.val := by
    rw [show i = Check.index η from rfl,Check.index_val v.1]
    exact v.2
  obtain ⟨q,l,m,g⟩ := hit t (entry h i) p
  refine ⟨q,l,m,?_⟩
  intro r u k x e
  let L := row t (entry h i) m k
  obtain ⟨a,d,s,o,rfl⟩ := (groupName L.picks).choose_spec r.stem x e
  obtain ⟨b,b',z,f,w⟩ := L.sound (r.shift d)
    (Value.down _ ((Cond.shift_le d).trans u) (g k)) s o
  obtain ⟨c,c',w⟩ := (Sample.chosen h i k).choose_spec b z w
  have cr := c'.trans (b'.trans (Cond.shift_le d))
  obtain ⟨⟨y,E,B⟩,D⟩ := w j
  have law := h (idx η) (limit_idx v) c
  constructor
  · intro a d
    rw [law.2.1 k a y (Value.down _ cr d) E]
    exact Finset.mem_biUnion.mpr ⟨z,f,B⟩
  intro l' a d
  have f' : Menu.lower i k < i := by
    apply (ToType.mk.symm.lt_iff_lt).mp
    change (Menu.lower i k).toOrd.val < i.toOrd.val
    unfold i
    rwa [Check.index_val v.1]
  obtain ⟨w,e',b⟩ := D f'
  rcases (Finset.le_sup (f := Prod.snd) f).eq_or_lt with eq|lt
  · change (C (idx η,s.sup Prod.snd,a)).atCond r at d
    rw [← eq] at d
    rwa [law.2.1 z.2 a w (Value.down _ cr d) e']
  exact b.trans (law.2.2.2.1 _ _ lt w a e' (Value.down _ cr d)).le

variable {a b c : Ordinal.{0}} {K : Game.Cuts a b c} {Y : Set c.ToType}

theorem align (v : Sample.Valid K Y) (p : Cond P X) :
    ∃ q ≤ p, ∃ m, Sample.Align K (back Cond.proj (book t h W)) C Y q m := by
  let T := back (Cond.proj (X := X)) (book t h W)
  suffices ∀ s : Set Ordinal.{0}, s.Finite → s ⊆ Menu.rows K Y →
      ∃ q ≤ p, ∃ m : ℕ, ∀ η ∈ s, ∃ n ≤ m, Sample.Tracks T C η n q from
    this _ (Menu.few K Y) Subset.rfl
  intro s fs
  induction s, fs using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨p,le_rfl,0,fun _ e => e.elim⟩
  | @insert i s _ _ ih =>
    intro g
    obtain ⟨q,l,m,e⟩ := ih (fun _ y => g (mem_insert_of_mem _ y))
    obtain ⟨r,k,n,d⟩ := tracks t h W (v _ (g (mem_insert _ _))) q
    refine ⟨r,k.trans l,max m n,?_⟩
    rintro η (rfl|y)
    · exact ⟨n,le_max_right _ _,d⟩
    obtain ⟨b,a,u⟩ := e η y
    exact ⟨b,a.trans (le_max_left _ _),fun z l => u z (l.trans k)⟩

end Envelope

open HighPath HighPath.NamedGame Moore Ordinal
variable {θ : Cardinal.{0}}

theorem compact (u : HighPath.Answers P θ) (t : Local.Traces P)
    {T : Moore.Iteration.Table (Cond P X)} (h : Moore.Iteration.Ladder T) (s : ℕ → Value P) :
    ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c < θ.ord ∧
    ∃ (K : Game.Cuts a b c) (J : Type) (R : HighPath.Display.Screen (Cond P X) J K T),
      ∀ x, R.word x = fun i => BooleanTest.pull Cond.proj (s i) := by
  obtain ⟨a,b,c,l,d,g,e,K,⟨U⟩⟩ := u (Envelope.book t h s)
  let V := backChain (Cond.proj (X := X)) U
  have serves : V.Serves T := fun m y => Envelope.align t h s (V.valid m y) _
  exact ⟨a,b,c,l,d,g,Cardinal.lt_ord.mpr e,K,Display.Node c,
    Display.display V h serves (fun _ => ⊥) (fun i _ => i),fun _ => rfl⟩

end
end PaperII.HighRandom
