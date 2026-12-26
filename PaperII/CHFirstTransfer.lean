import PaperII.CHFirstCommon
import PaperII.TowerProject

/-! # Projecting the ground small-output tests to a letter

A test on a cut of the full iteration is a dense labelled relation.
We store its graph as one set of plans. No injectivity of the labels,
coherence outside the dense set or canonical choice of case is necessary.
-/
namespace PaperII.CHFirst
open Neutral.Long Set
open Moore.Iteration.Skolem (Often)
open HighPath HighPath.Cell
open scoped Classical
noncomputable section

variable {θ : K} {L : Book θ} {W : Neutral.Long.Run L}
  {A : Set (Stage θ)} {p q : Whole L} {i : Stage θ}
  (code : Whole L × Small ↪ Whole L)

def graph (g : Set (Whole L × Small)) := HighPath.Cell.many (code '' g)

def value (x : Small) := plan (code (Plan.blank L univ,x))

theorem graph_inj : Function.Injective (graph code) :=
  (mi (L := L)).comp (image_injective.mpr code.injective)

theorem value_inj : Function.Injective (value code) :=
  (pi (L := L)).comp (code.injective.comp (fun _ _ e => (Prod.mk.inj e).2))

def whole (W : Neutral.Long.Run L) : Towers.MasterTest L := fun m A p =>
  ∀ g : Set (Whole L × Small), graph code g ∈ m →
    (∀ q, ∃ y x, Le W A y q ∧ (y,x) ∈ g) →
    ∀ r, Le W A r p → ∃ y x, (y,x) ∈ g ∧ value code x ∈ m ∧
      ∃ t, Le W A t r ∧ Le W A t y

theorem whole_down {m} (h : whole code W m A p) (l : Le W A q p) :
    whole code W m A q := fun _ a b _ e => h _ a b _ (e.trans l)

theorem blank (W : Neutral.Long.Run L) : Often fun m => ∀ p, whole code W m ∅ p := by
  have h := visit (graph_inj code) fun g => select (value code) (fun x => ∃ y, (y,x) ∈ g)
  refine h.mono ?_
  intro m k p g a d r _
  obtain ⟨y,x,_,z⟩ := d r
  obtain ⟨u,n,v,t⟩ := k g a ⟨x,y,z⟩
  exact ⟨v,u,t,n,r,Le.self _ _ _,fun _ j => j.elim⟩

def relation (j : Small ↪ Option (L i)) (d : Set (Neutral.Long.Next L i)) :=
  {y : Whole L × Small | (y.1.cut i,j y.2) ∈ d}

theorem prior (W : Neutral.Long.Run L) (i : Stage θ) (j : Small ↪ Option (L i)) :
    letI := W.before i
    Often fun m => ∀ p, whole code W m (Iio i) p → master j (entries m i) (p.cut i) := by
  let _ := W.before i
  have ask := visit ((li (L := L) i).comp (show Function.Injective Tag.after from
    fun _ _ eq => Tag.after.inj eq)) fun d => Often.include_one (graph code (relation j d))
  have read := visit (value_inj code) fun x =>
    Often.include_one (localCell i (Tag.after (output j x)))
  refine (ask.and read).mono ?_
  rintro m ⟨a,b⟩ p g d f n e r l
  have dense : ∀ q : Whole L, ∃ y x, Le W (Iio i) y q ∧ (y,x) ∈ relation j (assigned j d f) := by
    intro q
    obtain ⟨v,h,k⟩ := e (q.cut i)
    refine ⟨v.send,f v,of_cut (by rwa [Plan.restore]),?_⟩
    change (v.send.cut i,j (f v)) ∈ assigned j d f
    rw [Plan.restore]
    exact mem_image_of_mem _ k
  obtain ⟨y,x,s,v,t,u,w⟩ := g _ (a _ n) dense r.send (of_cut (by rwa [Plan.restore]))
  obtain ⟨z,h,eq⟩ := s
  have eqv : (z,j (f z)) = (y.cut i,j x) := eq
  obtain ⟨y',w'⟩ := Prod.mk.inj eqv
  subst z
  rw [← j.injective w'] at v
  exact ⟨_,h,⟨t.cut i,by simpa only [Plan.restore] using u.cut,w.cut⟩,b _ v⟩

theorem at_letter (v : Law (W.before i) (W i)) (j : Small ↪ Option (L i))
    (h : Towers.Common (W.before i) (W i) (@master (Past L i) (L i) (W.before i) j)) :
    Towers.CommonAt W i (whole code W) :=
  Towers.project_common v h (prior code W i j)

end
end PaperII.CHFirst
