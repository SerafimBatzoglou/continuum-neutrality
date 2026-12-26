import PaperII.SmallBook
import PaperII.Uniform

/-! # One long iteration for the second CH solution

Stages are chosen in the original universe. Collapse stages are
cofinal. There is no assumption on the initial continuum here. -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {θ : Long.K} {L : Book θ} {W : Run L}
variable {i : Stage θ}

def Service {P E : Type} [Preorder P] (N : Input P) (F : Preorder (P × Option E)) : Prop :=
  ∀ (R : Type) [Preorder R] (π : @Projection R (P × Option E) _ F) (ρ : Projection R P),
    (∀ p, (π.proj p).1 = ρ.proj p) → ∀ M : Input R, UBool.ExtendsInput ρ M N → UBool.Serves M

theorem uniform_step {P E : Type} [Preorder P] (N : Input P) (t : Total P)
    (e : Mix.Coding (Uniform.task N t).system E) : Service N e.order := by
  intro R order π ρ same M m
  have eq : CHSecond.Task.factor e π = ρ := by
    have u : (CHSecond.Task.factor e π).proj = ρ.proj := funext same
    generalize CHSecond.Task.factor e π = z at *
    cases z
    cases ρ
    congr
  exact Uniform.success N t m (eq ▸ CHSecond.Task.serves e π t)

def Gives (big : ℵ₁ < θ) (F : Preorder (Long.Next L i))
    (u : Aside.Here L BCode.b i) :=
  @Answer θ _ F big BCode.b (up (blank L i)) (SmallName.map up ∘ u)

def Scheduled (big : ℵ₁ < θ) (test : Rule L) : Rule L :=
  fun j O F =>
    Law O F ∧ test j O F ∧
    (agenda θ (Page L) j = some (.inl ()) → Drop j F) ∧
    (∀ x, agenda θ (Page L) j = some (.inr (.inl x)) →
      @Ready θ BCode.b _ O _ (front x j) → Gives big F (front x j)) ∧
    ∀ a, agenda θ (Page L) j = some (.inr (.inr a)) →
      ∀ N : @Input _ O, @Reads θ L j O a N → @Service _ (L j) O N F

abbrev Allowed (test : Rule L) : Rule L := fun j O F => Law O F ∧ test j O F

structure Preservation (test : Rule L) : Prop where
  past : ∀ W i, Safe (Allowed test) W (Iio i) → @Total (Past L i) (W.before i)
  last : ∀ W, Safe (Allowed test) W univ → @Total (Whole L) W.last

structure Steps (big : ℵ₁ < θ) (test : Rule L) : Prop where
  collapse : ∀ i (O : Preorder (Past L i)), @Total _ O →
    ∃ F, Allowed test i O F ∧ Drop i F
  diagram : ∀ i (O : Preorder (Past L i)), @Total _ O →
    (∀ p, O.le p (blank L i)) →
    ∀ u : Aside.Here L BCode.b i, @Ready θ BCode.b _ O _ u → (∀ k, Narrow (u k)) →
    ∃ F, Allowed test i O F ∧ Gives big F u
  lists : ∀ i (O : Preorder (Past L i)), @Total _ O →
    ∀ N : @Input _ O, ∃ F, Allowed test i O F ∧ @Service _ (L i) O N F

variable {big : ℵ₁ < θ} {test : Rule L}

theorem advances (pr : Preservation test) (st : Steps big test) :
    Advances (Scheduled big test) := by
  intro W j v
  have u : Safe (Allowed test) W (Iio j) := fun k a => ⟨(v k a).1,(v k a).2.1⟩
  have t := pr.past _ _ u
  have high := prior_high (W := W) (i := j) fun k a => (u k a).1
  let _ := W.before j
  by_cases b : ∃ x, agenda θ (Page L) j = some (.inr (.inl x)) ∧ Ready BCode.b (front x j)
  · obtain ⟨x,d,r⟩ := b
    obtain ⟨F,⟨l,m⟩,g⟩ := st.diagram _ _ t high _ r (fun k => (x k).property.map _)
    refine ⟨F,l,m,fun a => (by cases a.symm.trans d),?_,fun _ a => (by cases a.symm.trans d)⟩
    intro y e _
    cases e.symm.trans d
    exact g
  by_cases a : ∃ y, agenda θ (Page L) j = some (.inr (.inr y)) ∧
      ∃ N : Input (Past L j), Reads y N
  · obtain ⟨y,d,N,r⟩ := a
    obtain ⟨F,⟨l,m⟩,g⟩ := st.lists _ _ t N
    refine ⟨F,l,m,fun a => (by cases a.symm.trans d),fun _ a => (by cases a.symm.trans d),?_⟩
    intro z e M w
    cases e.symm.trans d
    have eq : M = N := CH.atCell_inj (funext fun u => (w u).trans (r u).symm)
    exact eq.symm ▸ g
  obtain ⟨F,⟨l,m⟩,g⟩ := st.collapse _ _ t
  exact ⟨F,l,m,fun _ => g,fun x e q => (b ⟨x,e,q⟩).elim,
    fun y e N q => (a ⟨y,e,N,q⟩).elim⟩

theorem second (h : θ.IsInaccessible) (b : Long.Bounded L)
    (pr : Preservation test) (st : Steps big test) : Low θ Q := by
  let W := iterate (Scheduled big test)
  have g : ∀ j, Scheduled big test j (W.before j) (W j) := works (advances pr st)
  have v : W.Valid := fun i => (g i).1
  have safe : Safe (Allowed test) W univ := fun i _ => ⟨(g i).1,(g i).2.1⟩
  have t := pr.last W safe
  have d := cofinal h b (W := W) fun i => (g i).2.2.1
  let _ := W.last
  have fr := frame h b v d t
  have diagram : Boolean.Forces (Whole L) BCode.b := by
    apply claim h fr
    intro x
    obtain ⟨i,r⟩ := ready h v d x
    obtain ⟨j,l,a⟩ := later h (page_size h b) (.inr (.inl x)) i
    obtain ⟨m,u⟩ := r j l
    exact ⟨_,Run.high v,answered v big x m ((g j).2.2.2.1 x a u)⟩
  have lists : Boolean.Forces (Whole L) Pred.uClaim := by
    apply UBool.literal fr
    intro M
    obtain ⟨i,a,m,N,k,e⟩ := find_page h b v M
    let _ := W.before i
    let _ := W i
    exact (g i).2.2.2.2 a m N k (Whole L) (Run.stepCut v i).map (Run.initCut v i).map
      (fun _ => rfl) M e
  exact ⟨Whole L,W.last,inferInstance,fr,CHDom.combine fr diagram lists,
    FirstCollapse.endpoint h t fr.second⟩

end
end PaperII.Small
