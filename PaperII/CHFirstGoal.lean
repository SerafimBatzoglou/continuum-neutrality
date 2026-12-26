import PaperII.CHFirstPlain

/-! # The local semiproper tower test -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

open HighPath.Tag
open Neutral.ListStep

def pairCode (h : Option E × Small ↪ Option E)
    (w : (P × Option E) × Small) := (w.1.1,h (w.1.2,w.2))

omit [Preorder P] in
theorem pair_inj (h : Option E × Small ↪ Option E) :
    Function.Injective (pairCode (P := P) h) := by
  rintro ⟨⟨p,x⟩,y⟩ ⟨⟨q,u⟩,v⟩ d
  obtain ⟨rfl,g⟩ := Prod.mk.inj d
  cases h.injective g
  rfl

def coded (h : Option E × Small ↪ Option E) (d : Set ((P × Option E) × Small)) :=
  after (P := P) (pairCode h '' d)

omit [Preorder P] in
theorem coded_inj (h : Option E × Small ↪ Option E) :
    Function.Injective (coded (P := P) h) :=
  (show Function.Injective (HighPath.Tag.after (P := P) (Q := P × Option E)) from
    fun _ _ e => HighPath.Tag.after.inj e).comp (image_injective.mpr (pair_inj _))

def Resolved {Q : Type} (O : Preorder P) (M : Set (HighPath.Tag P Q)) (r : P) :=
  ∀ d ∈ before ⁻¹' M, (∀ p, ∃ q ∈ d, O.le q p) →
    ∃ y ∈ HighPath.Tag.past ⁻¹' M, y ∈ d ∧ O.le r y

def Satisfies (F : Preorder (P × Option E)) (j : Small ↪ Option E)
    (h : Option E × Small ↪ Option E) (M : Set (HighPath.Tag P (P × Option E)))
    (x : P × Option E) :=
  ∀ d, coded h d ∈ M → (∀ q, ∃ y z, F.le y q ∧ (y,z) ∈ d) →
    ∃ y z, (y,z) ∈ d ∧ after (output j z) ∈ M ∧ F.le x y

def SemiTower (O : Preorder P) (F : Preorder (P × Option E)) (j : Small ↪ Option E)
    (h : Option E × Small ↪ Option E) :=
  ∃ (ok : Set (HighPath.Tag P (P × Option E)) → Prop)
    (K : Towers.Knows (HighPath.Tag P (P × Option E))),
    Often ok ∧ Towers.Suitable K ∧
    ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
      (M : J → Set (HighPath.Tag P (P × Option E))), Towers.Chain ok K M →
      ∀ r, (∀ k, Resolved O (M k) r) →
      ∀ x, HighPath.Tag.next x ∈ M ⊥ → O.le r x.1 →
        ∃ s, O.le s r ∧ ∃ a, F.le (s,a) x ∧ ∀ k, Satisfies F j h (M k) (s,a)

variable {θ : Long.K} {B : Long.K → Prop} (s : Source θ B)

theorem pack_room (i : Stage θ) :
    #(Option (Aside.Labels s i) × Small) ≤ #(Option (Aside.Labels s i)) := by
  have le : #(Aside.Labels s i) ≤ #(Option (Aside.Labels s i)) :=
    mk_le_of_injective (f := some) (fun _ _ e => Option.some.inj e)
  have hu : ℵ₀ ≤ #(Aside.Labels s i) := by
    change ℵ₀ ≤ #(Index (2 ^ (s.line i).c))
    rw [mk_ord_toType]
    exact (s.large _ (s.line i).mc).aleph0_lt.le.trans (cantor _).le
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact mul_le_of_le (hu.trans le) le_rfl ((room s i).trans le)

def paired (i : Stage θ) : Option (Aside.Labels s i) × Small ↪ Option (Aside.Labels s i) :=
  Classical.choice ((le_def _ _).mp (pack_room s i))

def semi : Rule (Aside.Labels s) := fun i O F =>
  SemiTower O F (mark s i) (paired s i)

end
end PaperII.CHFirst
