import PaperII.HighPathStage

/-!
# Scheduling procedures in the original long order

A scheme chooses a concrete procedure over each proper prefix and
each table. The long order uses the original ordinal alphabet. At a
stage carrying a table, the full order projects to the actual chosen
procedure, with the prescribed prefix, and with the same table read
on every subset. This is an order statement independent of later
generic interpretation.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

open Cardinal
open Neutral.Long.Weak (FitsOrder P Input cap labels)

abbrev Age (i : Stage θ) := i.toOrd.val.ToType

abbrev Scheme (θ : K) := ∀ i : Stage θ, ∀ O : Preorder (P i),
  @FitsOrder _ O (cap i) → @Input _ O → @Procedure _ O (cap i) (Age i)

theorem age_small (i : Stage θ) : #(Age i) < cap i := by
  rw [Age,mk_toType,← past_card]
  exact (Weak.enough i).2.1

/-- The initial Cohen and collapse pieces. Subsequent pieces can
depend on the prefix and on the full local table. -/
def initial (θ : K) : Scheme θ :=
  fun i O o x => @beginning _ O _ (Weak.enough i).1 o _ (age_small i) x.1

namespace Procedure

def Presents {P E : Type} [Preorder P] {ρ : K} {D : Type} (b : Procedure P ρ D)
    (F : Preorder (P × E)) :=
  ∃ f : E → b.alphabet, Reindex b.action.order Prod.fst F Prod.fst (fun u => (u.1,f u.2))

theorem pad {P : Type} [Preorder P] {ρ : K} {D : Type} (b : Procedure P ρ D) :
    ∃ s : Index ρ → b.alphabet, Function.Surjective s := by
  have : Nonempty b.alphabet := ⟨b.action.top⟩
  obtain ⟨f⟩ := (le_def _ _).mp (b.small.le.trans (mk_ord_toType ρ).ge)
  exact ⟨_,Function.invFun_surjective f.injective⟩

end Procedure

namespace Scheme
variable (g : Scheme θ)

def acts (i : Stage θ) (O : Preorder (P i)) (G : Weak.NameAt i O) (x : @Input _ O) :=
  let _ := O
  ∃ o, ∀ F, Weak.Represented G F → (g i O o x).Presents F

abbrev test := tests g.acts
abbrev run := Weak.order g.test

theorem single : Weak.Single g.test := by
  constructor
  intro _ i O _ _ o _ x
  let _ := O
  let b := g i O o x
  obtain ⟨s,h⟩ := b.pad
  obtain ⟨u,k⟩ := h b.action.top
  refine ⟨b.action.system s u k,Block.properLetter b.good s u k h,⟨o,?_⟩,?_⟩
  · rintro _ ⟨c,rfl⟩
    obtain ⟨f,l,_⟩ := b.action.presentation s u k h c
    exact ⟨f,l⟩
  intro a
  exact b.action.assignment s u k h (b.collapses ⟨Ordinal.ToType.mk ⟨0,a⟩⟩)

theorem prepared (h : θ.IsInaccessible) : Weak.Prepared g.test :=
  Weak.result h (tests_preservation g.acts) g.single

theorem valid : g.run.Valid := Weak.valid (tests_preservation g.acts) g.single

def Play (W : Run (labels θ)) :=
  let _ := W.last
  ∀ x : Input (Weak.Poset θ), ∃ i : Stage θ,
    let _ := W.before i
    ∃ o : FitsOrder (P i) (cap i),
      let b := g i (W.before i) o (Weak.page i)
      let _ := b.action.order
      ∃ π : Projection (Weak.Poset θ) (P i × b.alphabet),
        (∀ p, (π.proj p).1 = p.cut i) ∧
        ∀ G, Weak.read x G = Weak.read (Weak.page i) (Prod.fst '' (π.proj '' G))

theorem projects (i : Stage θ) :
    let _ := g.run.last
    let _ := g.run.before i
    ∃ o,
      let b := g i (g.run.before i) o (Weak.page i)
      let _ := b.action.order
      ∃ π : Projection (Weak.Poset θ) (P i × b.alphabet),
        ∀ p, (π.proj p).1 = p.cut i := by
  let _ := g.run.last
  let _ := g.run.before i
  let _ := g.run i
  obtain ⟨_,_,⟨o,d⟩,r⟩ := (works (Weak.advances (tests_preservation g.acts) g.single) i).1
  let b := g i (g.run.before i) o (Weak.page i)
  let _ := b.action.order
  obtain ⟨f,k⟩ := d _ r
  let u (p : Weak.Poset θ) := (p.cut i,f (p.val i))
  have mono : Monotone u :=
    fun _ _ l => (k.reflects _ _).mp (l i trivial)
  have lift (p y) (l : y ≤ u p) : ∃ t ≤ p, u t ≤ y := by
    obtain ⟨z,_,e⟩ := k.dense y
    have j := (k.reflects z (p.view i)).mpr (le_trans e l)
    obtain ⟨q,a,v⟩ := (Run.stepCut g.valid i).lift p z j
    have eq : q.view i = z := v
    refine ⟨q,a,?_⟩
    change ((q.view i).1,f (q.view i).2) ≤ y
    rwa [eq]
  exact ⟨o,⟨u,mono,lift⟩,fun _ => rfl⟩

theorem play (h : θ.IsInaccessible) : g.Play g.run := by
  let _ := g.run.last
  intro x
  obtain ⟨i,e⟩ := Weak.every h (Weak.bounded_labels h) g.valid x
  let _ := g.run.before i
  obtain ⟨o,π,k⟩ := g.projects i
  let _ := (g i (g.run.before i) o (Weak.page i)).action.order
  refine ⟨i,o,π,k,?_⟩
  intro G
  rw [← e,Weak.read_lift,image_image]
  have eq : (fun x => (π.proj x).1) = (Run.initCut g.valid i).proj := funext k
  rw [eq]

def pull {U V : Type} [Preorder U] [Preorder V] (π : Projection U V) (x : Input V) :
    Input U := ⟨x.1,fun i => BooleanTest.pull π (x.2 i)⟩

/-- The equality is of ground Boolean names, before applying any filter. -/
theorem scheduled (h : θ.IsInaccessible) :
    let _ := g.run.last
    ∀ x : Input (Weak.Poset θ), ∃ i : Stage θ,
      let _ := g.run.before i
      ∃ o,
        let b := g i (g.run.before i) o (Weak.page i)
        let _ := b.action.order
        ∃ π : Projection (Weak.Poset θ) (P i × b.alphabet),
          (∀ p, (π.proj p).1 = p.cut i) ∧ x = pull π (pull b.action.projection (Weak.page i)) := by
  intro _ x
  obtain ⟨i,e⟩ := Weak.every h (Weak.bounded_labels h) g.valid x
  let _ := g.run.before i
  obtain ⟨o,π,k⟩ := g.projects i
  let _ := (g i (g.run.before i) o (Weak.page i)).action.order
  refine ⟨i,o,π,k,?_⟩
  rw [← e]
  refine congrArg (Sigma.mk (Weak.page i).1) ?_
  funext j
  apply Value.ext
  intro p
  change ((Weak.page i).2 j).atCond (p.cut i) ↔ ((Weak.page i).2 j).atCond (π.proj p).1
  rw [k]

end Scheme

theorem initial_preparation (h : θ.IsInaccessible) :
    Weak.Prepared (initial θ).test := Scheme.prepared (initial θ) h

end
end PaperII.HighPath
