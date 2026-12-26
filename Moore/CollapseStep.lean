import Moore.CollapseBinary
import Moore.CollapseProper
import Moore.SmallMA

/-!
# The proper forcing axiom implies the first sentence

The forcing pairs a countable initial part of a list of branches with
a finite coloring of nodes known to survive deletion. We prove its
properness using the bound on possible witnesses for each antichain.
-/
namespace Moore.PhiTree.Collapse
open Branches Set Cardinal
open Continuum (Compatible)
open scoped Classical
noncomputable section
variable {X : Type} {T : Tree X}

structure Step (T : Tree X) where
  pre : Prefix T
  paint : Mixed.Color T
  legal : ∀ z ∈ paint.val, pre.Active z.1

namespace Step

instance : Preorder (Step T) where
  le p q := p.pre ≤ q.pre ∧ p.paint ≤ q.paint
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans b.2⟩

def start (T : Tree X) : Step T :=
  ⟨⟨(exists_strict_bound countable_empty).choose,fun _ => none⟩,
    ⟨∅,by simp [Wide.Valid]⟩,by simp⟩

theorem lift (p : Step T) (r : Prefix T) (h : r ≤ p.pre) :
    ∃ v ≤ p, v.pre = r :=
  ⟨⟨r,p.paint,fun z hz => Prefix.down h (p.legal z hz)⟩,⟨h,le_rfl⟩,rfl⟩

theorem compat {p q : Step T} (h : Compatible p.pre q.pre)
    (k : Compatible p.paint q.paint) : Compatible p q := by
  obtain ⟨s,sp,sq⟩ := h
  obtain ⟨a,ap,aq⟩ := k
  have sub : p.paint.val ∪ q.paint.val ⊆ a.val := Finset.union_subset ap aq
  let u : Mixed.Color T := ⟨p.paint.val ∪ q.paint.val,⟨fun _ _ => mem_univ _,
    fun z hz w hw => a.ok.2 _ (sub hz) _ (sub hw)⟩⟩
  have ok : ∀ z ∈ u.val, s.Active z.1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with m|m
    · exact Prefix.down sp (p.legal _ m)
    · exact Prefix.down sq (q.legal _ m)
  exact ⟨⟨s,u,ok⟩,⟨sp,Finset.subset_union_left⟩,⟨sq,Finset.subset_union_right⟩⟩

theorem proper (large : ℵ₁ < (2 : Cardinal.{0}) ^ ℵ₀) (size : #X ≤ ℵ₁) :
    Proper (Step T) := by
  have cl : Closed (Prefix T) := fun s h _ => Prefix.bound s h
  refine cl.proper pre (fun _ _ l => l.1) ?_ ?_
  · intro p r l
    obtain ⟨v,h,e⟩ := lift p r l
    exact ⟨v,h,e.le⟩
  intro A anti b
  by_contra! bad
  have big : Relative.Big (fun p : A => p.val.pre) id b := by
    intro s sb cnt
    apply bad s sb
    apply cnt.mono
    intro i h
    exact ⟨i,h,rfl⟩
  obtain ⟨p,q,ne,h,k⟩ := color (live := Prefix.Active (T := T)) cl.cover
    (fun l m => Prefix.down l m) (Prefix.thin large size) (fun p : A => p.val.pre)
    (fun p => p.val.paint) b big (fun p => p.val.legal)
  exact anti p.property q.property (fun e => ne (Subtype.ext e)) (compat h k)

def visit (x : X) : Set (Step T) :=
  {p | T.ht x ≤ p.pre.stop ∧ (p.pre.Active x → ∃ n, (x,n) ∈ p.paint.val)}

theorem dense (x : X) (p : Step T) : ∃ r ≤ p, r ∈ visit x := by
  obtain ⟨s,l,m⟩ := Prefix.reach p.pre (T.ht x)
  obtain ⟨u,up,rfl⟩ := lift p s l
  by_cases e : u.pre.Active x
  · let A := {y | u.pre.Active y}
    have good : Wide.Valid T A u.paint.val := ⟨u.legal,u.paint.ok.2⟩
    obtain ⟨a,g,k,t⟩ := Wide.assignment_dense good (x := x) e
    let v : Step T := ⟨u.pre,⟨a,⟨fun _ _ => mem_univ _,g.2⟩⟩,g.1⟩
    have vu : v ≤ u := ⟨le_rfl,k⟩
    exact ⟨v,vu.trans up,m,fun _ => t⟩
  exact ⟨u,up,m,fun a => (e a).elim⟩

end Step
end
end Moore.PhiTree.Collapse
