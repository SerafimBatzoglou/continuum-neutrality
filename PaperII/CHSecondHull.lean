import PaperII.CHSecondComplete
import PaperII.TowerStep

/-! # Tracing mixed forcing hulls onto the four tower sorts -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

open Moore.Iteration.Skolem (Often Rule Outputs)
namespace Stages
open HighPath.Tag (past before next after)

abbrev Lang (P E : Type) := HighPath.Tag P (P × Option E)
abbrev Base (P E : Type) := Set (Lang P E)

variable {c : Mix.Coding T.system E} {M : ModelOf c} {m n : Base P E}

variable (c)
def code : Lang P E ↪ Tag c where
  toFun
    | .past p => .pre p
    | .before D => .request D
    | .next x => .name x
    | .after D => .task D
  inj' := by rintro (_|_|_|_) (_|_|_|_) h <;> cases h <;> rfl

def readName : Rule (Tag c)
  | [.name x] => pickOne Tag.part (fun s => Task.pure c s = x.2)
  | _ => ⟨∅,countable_empty⟩

def hullRule (add : Rule (Tag c)) :=
  Iteration.Skolem.together (rule c) (Iteration.Skolem.together (readName c) add)

def tags (add : Rule (Tag c)) (m : Base P E) :=
  Iteration.Skolem.hull (hullRule c add) (code c '' m)

def Good (add : Rule (Tag c)) (m : Base P E) :=
  m.Countable ∧ (code c ⁻¹' tags c add m) = m

theorem often (add : Rule (Tag c)) : Often (Good c add) := by
  refine ⟨Iteration.Skolem.induced (hullRule c add) (code c),?_⟩
  intro m sm cl
  obtain ⟨S,_,b,h⟩ := Iteration.Skolem.ambient (hullRule c add) (code c) sm cl
  refine ⟨sm,Subset.antisymm ?_ fun x l =>
    Iteration.Skolem.contains _ _ (mem_image_of_mem _ l)⟩
  intro x k
  have sub : code c '' m ⊆ S := image_subset_iff.mpr h.symm.subset
  exact h ▸ (show x ∈ code c ⁻¹' S from Iteration.Skolem.hull_le b sub k)

variable {c} {add : Rule (Tag c)} (h : Good c add m)

namespace Good

def model (h : Good c add m) : ModelOf c :=
  ⟨tags c add m,Iteration.Skolem.countable _ (h.1.image _),
    (Iteration.Skolem.closed_union.mp (Iteration.Skolem.closed_hull (hullRule c add) _)).1⟩

theorem extra (h : Good c add m) : Iteration.Skolem.Closed add h.model.mem :=
  (Iteration.Skolem.closed_union.mp (Iteration.Skolem.closed_union.mp
    (Iteration.Skolem.closed_hull (hullRule c add) _)).2).2

theorem mono {k : Good c add n} (l : m ⊆ n) (h : Good c add m) : h.model.mem ⊆ k.model.mem :=
  Iteration.Skolem.hull_mono _ (image_mono l)

include h
theorem bases : h.model.bases = HighPath.Tag.past ⁻¹' m := congrArg (HighPath.Tag.past ⁻¹' ·) h.2
theorem demands : h.model.demands = before ⁻¹' m := congrArg (before ⁻¹' ·) h.2
theorem names : h.model.names = next ⁻¹' m := congrArg (next ⁻¹' ·) h.2
theorem sets : Tag.task ⁻¹' h.model.mem = after ⁻¹' m := congrArg (after ⁻¹' ·) h.2

theorem item (u : next (Task.pair c p s) ∈ m) : s ∈ h.model.parts := by
  have l : Tag.name (Task.pair c p s) ∈ h.model.mem := (show _ ∈ h.model.names from h.names.symm ▸ u)
  have b := (Iteration.Skolem.closed_union.mp (Iteration.Skolem.closed_union.mp
    (Iteration.Skolem.closed_hull (hullRule c add) (code c '' m))).2).1
  obtain ⟨t,g,e⟩ := pickedOne (Tag.part (c := c)) (fun t => Task.pure c t = Task.pure c s) ⟨s,rfl⟩
  have eq := congrArg c.name e
  rw [Task.pure_eq,Task.pure_eq] at eq
  have ht : ((Mix.Name.pure (P := P) (some t)).val (some s)).atCond p := by rw [eq]; exact rfl
  obtain rfl := Option.some.inj (show some t = some s from ht)
  exact b [Tag.name (Task.pair c p t)] (by simp only [List.mem_singleton, forall_eq]; exact l) g
end Good

variable (c) (add : Rule (Tag c))
theorem often_part [Nonempty P] (s : Part) : Often (fun m => ∀ h : Good c add m, s ∈ h.model.parts) :=
  (Often.include_one (next (Task.pair c (Classical.arbitrary P) s))).mono fun _ k h => h.item k

theorem often_high [Nonempty P] (δ : I) :
    Often (fun m => ∀ h : Good c add m, δ < h.model.height) :=
  (often_part c add (part δ zeroPart.words)).mono fun _ k h =>
    (h.model.level _).mp (h.model.top_known (k h))

theorem often_mem [Nonempty P] (x : Tag c) :
    Often (fun m => ∀ h : Good c add m, x ∈ h.model.mem) := by
  cases x with
  | lvl i => exact (often_high c add i).mono fun _ k h => (h.model.level _).mpr (k h)
  | pre p =>
    exact (Often.include_one (HighPath.Tag.past (Q := P × Option E) p)).mono
      fun _ k h => (show p ∈ h.model.bases from by rw [h.bases];exact k)
  | request D =>
    exact (Often.include_one (before (Q := P × Option E) D)).mono
      fun _ k h => (show D ∈ h.model.demands from by rw [h.demands];exact k)
  | name x =>
    exact (Often.include_one (next (P := P) x)).mono
      fun _ k h => (show x ∈ h.model.names from by rw [h.names];exact k)
  | task D =>
    exact (Often.include_one (after (P := P) D)).mono
      fun _ k h => (show D ∈ Tag.task ⁻¹' h.model.mem from by rw [h.sets];exact k)
  | part s => exact often_part c add s
  | pair a =>
    exact ((often_part c add a.data).and
      (Often.include_one (HighPath.Tag.past (Q := P × Option E) a.base))).mono
      fun _ k h => h.model.sees ⟨by rw [h.bases];exact k.2,k.1 h⟩

variable {c add} {G : Set P}

def MasterAt (M : ModelOf c) (p : P) := ∀ D ∈ M.demands, Dense D → Master p M.bases D

theorem Good.master (h : Good c add m)
    (k : Towers.generic (inferInstance : Preorder P) m p) : MasterAt h.model p := by
  intro D d b
  rw [h.demands] at d
  rw [h.bases]
  exact k D d (fun x => (b x).imp fun _ t => t.symm)

theorem Good.generic (h : Good c add m) (k : Towers.Meets (inferInstance : Preorder P)
    (HighPath.Tag.past ⁻¹' m) (before ⁻¹' m) G) : Generic h.model.inside G := by
  rw [← h.bases,← h.demands] at k
  exact ⟨k.sub,k.directed,k.up,k.hits⟩

theorem master_of_lower (g : Generic M.inside G) (l : ∀ q ∈ G, p ≤ q) : MasterAt M p := by
  intro D h b r k
  obtain ⟨a,e,d⟩ := g.hits D h b
  exact ⟨a,g.sub e,d,r,le_rfl,k.trans (l _ e)⟩

theorem Good.meets {x : P × Option E} {J : Set (P × Option E)}
    (h : Good c add m) (v : h.model.Extends G x J) :
    Towers.Meets c.order (next ⁻¹' m) (after ⁻¹' m) J ∧ x ∈ J := by
  rw [← h.names,← h.sets]
  exact ⟨⟨v.sub,v.directed,v.up,fun D k d => v.hit _ ⟨k,d⟩⟩,v.start⟩

def family (c : Mix.Coding T.system E) (add : Rule (Tag c)) (a : Set (Base P E)) :=
  {M : ModelOf c | ∃ m ∈ a, ∃ h : Good c add m, M = h.model}

theorem family_count (a : Set (Base P E)) (k : a.Countable) :
    (family c add a).Countable := by
  have : Countable {m ∈ a | Good c add m} :=
    (k.mono (show {m ∈ a | Good c add m} ⊆ a from fun _ t => t.1)).to_subtype
  apply (countable_range (fun m : {m ∈ a | Good c add m} => m.property.2.model)).mono
  rintro _ ⟨m,b,h,rfl⟩
  exact ⟨⟨m,b,h⟩,rfl⟩

def Gap (c : Mix.Coding T.system E) (add : Rule (Tag c)) (a : Set (Base P E)) (m : Base P E) :=
  ∀ h : Good c add m, ∀ N ∈ family c add a, N.height < h.model.height

theorem suitable [Nonempty P] (c : Mix.Coding T.system E) (add : Rule (Tag c)) :
    Towers.Suitable (Gap c add) := by
  intro a k
  have := (family_count (c := c) (add := add) a k).to_subtype
  exact (Often.count (fun N : family c add a => often_high c add N.val.height)).mono
    fun _ d h N i => d ⟨N,i⟩ h

theorem increasing {J : Type} [LinearOrder J] {M : J → Base P E}
    (d : Towers.Chain (Good c add) (Gap c add) M) :
    StrictMono fun i => (d.good i).model.height :=
  fun i j l => d.prior i j j l.le le_rfl (d.good j) _
    ⟨M i,mem_image_of_mem M (show i ∈ Ico i j from ⟨le_rfl,l⟩),d.good i,rfl⟩

end Stages

end
end PaperII.CHSecond
