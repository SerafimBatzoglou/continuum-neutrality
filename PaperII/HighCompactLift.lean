import PaperII.HighPathSingleRow

/-! # Pulling a compact menu and its chain through a projection

Each node and each entry is pulled back as a complete Boolean name.
A projected tail bound is lifted once. Every stronger condition then
satisfies the new test by agreement on the projected menu.
-/
namespace PaperII.HighPath.NamedGame
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Neutral.Long
noncomputable section

variable {P R : Type} [Preorder P] [Preorder R] {a b c : O} {K : Cuts a b c}

def backName (π : Projection R P) {X : Type} (m : Mix.Name P X) : Mix.Name R X where
  val x := BooleanTest.pull π (m.val x)
  single p := m.single (π.proj p)
  total p := by
    obtain ⟨q,l,x,h⟩ := m.total (π.proj p)
    obtain ⟨r,k,u⟩ := π.lift p q l
    exact ⟨r,k,x,(m.val x).down u h⟩

def back (π : Projection R P) (T : Menu.Book P) : Menu.Book R where
  col i m k := backName π (T.col i m k)
  bit i k := backName π (T.bit i k)

theorem back_agrees (π : Projection R P) (T : Menu.Book P) :
    BitMenu.Agrees π (back π T) T :=
  ⟨fun _ _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

theorem back_letters (π : Projection R P) (T : Menu.Book P) (i : I) (k : ℕ) :
    Sample.letters (back π T) i k = BooleanTest.pull π (Sample.letters T i k) := rfl

def backChain (π : Projection R P) {T : Menu.Book P} (U : Strand.Chain (Menu.demand K T)) :
    Strand.Chain (Menu.demand K (back π T)) where
  node i := backName π (U.node i)
  laws := by
    refine ⟨⟨fun l h => U.laws.down (π.mono l) h,
      fun x y => U.laws.one x y,fun h => U.laws.shape h,fun x y => U.laws.strict x y,?_⟩,?_,?_⟩
    · intro p j Y h i l
      obtain ⟨q,k,X,a⟩ := U.laws.fill (p := π.proj p) h i l
      obtain ⟨r,s,t⟩ := π.lift p q k
      exact ⟨r,s,X,U.laws.down t a⟩
    · intro p δ Y h lim z m
      obtain ⟨q,k,i,l,X,a,u⟩ := U.laws.cont (p := π.proj p) h lim z m
      obtain ⟨r,s,t⟩ := π.lift p q k
      exact ⟨r,s,i,l,X,U.laws.down t a,u⟩
    intro p δ Y h lim n
    obtain ⟨q,k,i,l,w⟩ := U.laws.tail (p := π.proj p) h lim n
    obtain ⟨r,s,t⟩ := π.lift p q k
    refine ⟨r,s,i,l,?_⟩
    intro v g j d e X m
    exact (back_agrees π T).trial K Y n X v (w _ ((π.mono g).trans t) j d e X m)
  covers p z := by
    obtain ⟨q,k,i,X,a,u⟩ := U.covers (π.proj p) z
    obtain ⟨r,s,t⟩ := π.lift p q k
    exact ⟨r,s,i,X,U.laws.down t a,u⟩

end
end PaperII.HighPath.NamedGame
