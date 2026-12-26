import PaperII.CHSecondClosedMix
/-! # Uniform lower bounds for the lifted countable filter -/
namespace PaperII.Small
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {θ : Long.K} {P E : Type} [Preorder P]

namespace ClosedStep
open HighPath
open HighPath.Tag (before next after)
open Moore.Iteration.Skolem (Often)
open CHSecond.Stages (Base Lang)

variable (A : HighPath.Block P (Option E)) {p q : P} {x y : P × Option E}
  {a b : Option E} {m : Base P E} {C : Set (Base P E)}

variable {G : Set P}

def meets (m : Base P E) (G : Set P) :=
  Towers.Meets (inferInstance : Preorder P) (HighPath.Tag.past ⁻¹' m) (before ⁻¹' m) G

def live (m : Base P E) (G : Set P) (x : P × Option E) := next x ∈ m ∧ x.1 ∈ G

theorem seek (v : A.Model m) (g : meets m G) (l : live m G x)
    {D : Set (P × Option E)} (d : after D ∈ m) (k : @Dense _ A.order D) :
    ∃ y, live m G y ∧ A.order.le y x ∧ y ∈ D := by
  have e := A.dense_cut (D := D) (fun p => (k p).imp fun _ w => w.symm) x
  obtain ⟨p,u,h⟩ := g.hits _ (v.cut x l.1 D d) (fun q => (e q).imp fun _ w => w.symm)
  obtain ⟨r,_,a,b⟩ := g.directed _ u _ l.2
  obtain ⟨y,w,t,yq,z⟩ := v.hit x l.1 D d p (g.sub u)
    (h.resolve_left (fun bad => bad ⟨r,a,b⟩))
  exact ⟨y,⟨w,yq.symm ▸ u⟩,z,t⟩

theorem common (cl : A.Closed) : Towers.Common (inferInstance : Preorder P) A.order
    (Towers.generic inferInstance) := by
  refine ⟨A.Model,fun _ _ => True, A.model,fun _ _ => Often.all fun _ _ => trivial,?_⟩
  intro M k G g x z b
  let m := M 0
  have v : A.Model m := k.good 0
  let S := {D : Set (P × Option E) | after D ∈ m ∧ @Dense _ A.order D}
  have sm : S.Countable :=
    (v.count.preimage (show Function.Injective HighPath.Tag.after from
      fun _ _ => HighPath.Tag.after.inj)).mono (fun _ l => l.1)
  obtain ⟨D,hd⟩ := sm.exists_eq_range ⟨univ,v.top,fun y => ⟨y,A.order.le_refl _,trivial⟩⟩
  have u (n) : D n ∈ S := hd.symm ▸ mem_range_self _
  let X := {y // live m G y}
  have step (n : ℕ) (a : X) : ∃ y : X, A.order.le y.val a.val ∧ y.val ∈ D n := by
    obtain ⟨y,m,l,d⟩ := seek A v g a.property (u n).1 (u n).2
    exact ⟨⟨y,m⟩,l,d⟩
  choose f he using step
  let a (n : ℕ) := Nat.rec (motive := fun _ => X) ⟨x,z,b⟩ f n
  let y (n : ℕ) := (a n).val
  have adv (n) : A.order.le (y (n+1)) (y n) ∧ y (n+1) ∈ D n := he n (a n)
  let _ := A.order
  have anti : Antitone y := antitone_nat_of_succ_le (fun n => (adv n).1)
  let H := {t | next t ∈ m ∧ ∃ n, A.order.le (y n) t}
  have mem (n) : y n ∈ H := ⟨(a n).property.1,n,A.order.le_refl _⟩
  obtain ⟨c,hc⟩ := common_bound A cl y fun n => (adv n).1
  refine ⟨H,⟨fun _ e => e.1,?_,?_,?_⟩,mem 0,c,?_⟩
  · rintro s ⟨_,i,l⟩ t ⟨_,j,h⟩
    exact ⟨_,mem (max i j),(anti (le_max_left ..)).trans l,(anti (le_max_right ..)).trans h⟩
  · rintro s ⟨_,i,l⟩ t e b
    exact ⟨e,i,l.trans b⟩
  · intro E e d
    obtain ⟨n,rfl⟩ := mem_range.mp (show E ∈ range D from hd ▸ (show E ∈ S from ⟨e,d⟩))
    exact ⟨_,mem (n+1),(adv n).2⟩
  rintro r l _ t ⟨_,i,d⟩
  exact (hc r (fun n => l _ (a n).property.2) i).trans d

end ClosedStep

end
end PaperII.Small
