import Moore.Outputs

/-!
Two countable families suffice at each successor. The first contains
the ordinal outputs of the finite games. The second contains the chosen
witnesses in the projected dense family and their ground supports.
-/
namespace Moore.Iteration.View
open Moore.Traces Set Ordinal Successor Skolem Skolem.Tag
open Successor.Stage (FiniteParts parts_count)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z J Y U : Type} [PartialOrder X] [OrderBot X]
  [Preorder Y] [Preorder U] {a b c : O} {hc : ω₁ < c} {K : Key}
  {F : Language A L W B} {i : O} {w : W} {P : Stage X Z J a b hc K}

variable (V : View F i w P Y) (D : DenseFamily A L U)
  (cuts : Game.Cuts a b c) (sel : Selector P.frame (V.projected D))

abbrev Atom (A : Type u) (L : Type v) (U : Type) := Skolem.Tag A L U

def ntag (x : X) : Atom A L U := raw (F.name (V.node x))
def ztag (z : Z) : Atom A L U := raw (V.item z)
def ctag (x : c.ToType) : Atom A L U := V.ztag (P.stamp x)
def Xs (s : Set (Atom A L U)) := {x | x = ⊥ ∨ V.ntag x ∈ s}
def Zs (s : Set (Atom A L U)) := V.ztag ⁻¹' s
def Cs (s : Set (Atom A L U)) := V.ctag ⁻¹' s

variable {s : Set (Atom A L U)}
omit [Preorder U] in
theorem small_x (distinct : V.Distinct) (hs : s.Countable) : (V.Xs s).Countable := by
  let low := {x | x ≠ ⊥ ∧ V.ntag x ∈ s}
  have count : low.Countable :=
    (show MapsTo (V.ntag (U := U)) low s from fun _ h => h.2).countable_of_injOn
      (fun _ h _ e eq => distinct _ _ h.1 e.1 (Tag.raw.inj eq)) hs
  apply ((countable_singleton (⊥ : X)).union count).mono
  intro x hx
  by_cases e : x = ⊥
  · exact Or.inl e
  exact Or.inr ⟨e,hx.resolve_left e⟩

omit [Preorder U] in
theorem small_z (hs : s.Countable) : (V.Zs s).Countable :=
  hs.preimage (fun _ _ e => V.item.injective (Tag.raw.inj e))

omit [Preorder U] in
theorem small_c (inj : Function.Injective P.stamp) (hs : s.Countable) :
    (V.Cs s).Countable := (V.small_z hs).preimage inj

def reports (v : Stage.Step X Z J) (y : Y × U) : Set (Atom A L U) :=
  (V.ntag '' (v.nodes : Set X)) ∪
  (⋃ x ∈ (v.nodes : Set X), V.ztag '' (v.dec x : Set Z)) ∪
  (if h : V.projected D v y then {plan h.choose, factor y.2} else ∅)

omit [Preorder U] in
theorem reports_count (v : Stage.Step X Z J) (y : Y × U) : (V.reports D v y).Countable := by
  unfold reports
  apply Countable.union (Countable.union (v.nodes.countable_toSet.image _)
    (v.nodes.countable_toSet.biUnion (fun x _ => (v.dec x).countable_toSet.image _)))
  split
  · exact (countable_singleton _).insert _
  exact countable_empty

def queries (s : Set (Atom A L U)) : Set (Atom A L U) :=
  ⋃ N ∈ FiniteParts (V.Xs s), ⋃ B ∈ FiniteParts (V.Zs s), ⋃ t ∈ FiniteParts (V.Cs s),
    V.ctag '' Stage.regionOp cuts P sel N B t

def replies (s : Set (Atom A L U)) : Set (Atom A L U) :=
  ⋃ N ∈ FiniteParts (V.Xs s),
    ⋃ r ∈ {r : Stage.Step X Z J | Stage.Bare N (V.Zs s) r},
      ⋃ l ∈ (N : Set X), ⋃ f ∈ FiniteParts (V.Xs s),
        ⋃ a ∈ sel.pick r l f, V.reports D a.1 a.2

def answers (s : Set (Atom A L U)) : Set (Atom A L U) :=
  V.queries D cuts sel s ∪ V.replies D sel s

theorem count (distinct : V.Distinct) (inj : Function.Injective P.stamp) (hs : s.Countable) :
    (V.answers D cuts sel s).Countable := by
  have xs := parts_count (V.small_x distinct hs)
  have zs := V.small_z hs
  apply Set.Countable.union
  · apply xs.biUnion
    intro N _
    apply (parts_count zs).biUnion
    intro B _
    apply (parts_count (V.small_c inj hs)).biUnion
    intro t _
    exact (Stage.regionOp_count cuts (P := P) (L := sel) (N := N) (B := B) t).image _
  · apply xs.biUnion
    intro N _
    apply (Stage.bare_count N zs).biUnion
    intro r _
    apply N.countable_toSet.biUnion
    intro l _
    apply xs.biUnion
    intro f _
    exact (sel.count r l f).biUnion fun a _ => V.reports_count D a.1 a.2

variable {m : X} {S : Set (Atom A L U)}
omit [Preorder U] in
theorem inside_x (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (x : X) (hx : x < m) (ne : x ≠ ⊥) : V.ntag x ∈ S := by
  have lt := (V.below x m ne nm).mp hx
  rw [em] at lt
  exact lt.2.1.1

omit [Preorder U] in
theorem inside_z (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (d : Z) : d ∈ P.body m ↔ V.ztag d ∈ S := by
  rw [← V.contains _ _ nm,em]
  exact ⟨fun h => h.1,fun h => ⟨h,V.level _⟩⟩

omit [Preorder U] in
theorem inside_c (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (v : c.ToType) : v ∈ P.node m ↔ V.ctag v ∈ S := by
  rw [P.proj,V.inside_z nm em]
  rfl

/-- Only finite subsets of the hull are fed to the name operations. -/
def Shuts (S : Set (Atom A L U)) : Prop :=
  ∀ s ⊆ S, s.Finite → V.answers D cuts sel s ⊆ S

theorem closes {ops : Operations F U} (internal : Operations.Internal ops S i w D)
    (out : ∀ t : List (Atom A L U), V.answers D cuts sel {x | x ∈ t} ⊆ Operations.active ops i w D t) :
    V.Shuts D cuts sel S := by
  intro s sub fin
  let t := fin.toFinset.toList
  have eq (x) : x ∈ t ↔ x ∈ s := by simp [t]
  have e : {x | x ∈ t} = s := Set.ext eq
  have h := (out t).trans (internal t (fun x hx => sub ((eq x).mp hx)))
  rwa [e] at h

omit [Preorder U] in
theorem basis (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (N : Finset X) (lower : ∀ x ∈ N, x < m)
    (B : Set Z) (fin : B.Finite) (sub : B ⊆ P.body m) :
    ∃ s ⊆ S, s.Finite ∧ N ∈ FiniteParts (V.Xs s) ∧ B ⊆ V.Zs s := by
  let a := {x ∈ (N : Set X) | x ≠ ⊥}
  refine ⟨V.ntag '' a ∪ V.ztag '' B,?_,
    ((N.finite_toSet.subset (show a ⊆ ↑N from fun _ h => h.1)).image _).union (fin.image _),
    ?_,fun x hx => Or.inr ⟨x,hx,rfl⟩⟩
  · rintro _ (⟨x,h,rfl⟩|⟨z,h,rfl⟩)
    · exact V.inside_x nm em x (lower _ h.1) h.2
    exact (V.inside_z nm em z).mp (sub h)
  · intro x hx
    exact or_iff_not_imp_left.mpr (fun ne => Or.inl ⟨x,⟨hx,ne⟩,rfl⟩)

theorem game_closed (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (cl : V.Shuts D cuts sel S) (N : Finset X) (lower : ∀ x ∈ N, x < m)
    (B : Finset Z) (sub : ↑B ⊆ P.body m) :
    Game.FClosed (Stage.regionOp cuts P sel N B) (P.node m) := by
  intro t ht j hc'
  obtain ⟨s,h,fin,n,b⟩ := V.basis nm em N lower B B.finite_toSet sub
  let a := s ∪ V.ctag '' (t : Set c.ToType)
  have sub' : a ⊆ S :=
    union_subset h (image_subset_iff.mpr fun x hx => (V.inside_c nm em x).mp (ht hx))
  have n' : N ∈ FiniteParts (V.Xs a) := fun x hx => (n hx).imp_right Or.inl
  have b' : B ∈ FiniteParts (V.Zs a) := fun _ hx => Or.inl (b hx)
  have t' : t ∈ FiniteParts (V.Cs a) := fun x hx => Or.inr ⟨x,hx,rfl⟩
  apply (V.inside_c nm em j).mpr
  apply cl a sub' (fin.union (t.finite_toSet.image _))
  exact Or.inl (mem_iUnion₂.mpr ⟨N,n',mem_iUnion₂.mpr ⟨B,b',mem_iUnion₂.mpr
    ⟨t,t',mem_image_of_mem _ hc'⟩⟩⟩)

def Known (S : Set (Atom A L U)) (d : Stage.Step X Z J) (y : Y × U) : Prop :=
  ∃ r, plan r ∈ S ∧ factor y.2 ∈ S ∧ V.Representative D d y r

theorem selector_closed (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (cl : V.Shuts D cuts sel S) (model : F.Model (objects S))
    (N : Finset X) (lower : ∀ x ∈ N, x < m)
    (r : Stage.Step X Z J) (hr : Stage.Bare N (P.body m) r)
    (l : X) (hl : l ∈ N) (f : Finset X) (hf : (f : Set X) ⊆ Iio l)
    (v : Stage.Step X Z J) (y : Y × U) (hy : (v,y) ∈ sel.pick r l f) :
    (∀ x ∈ v.nodes, x < m) ∧ (∀ x ∈ v.nodes, ↑(v.dec x) ⊆ P.body m) ∧ V.Known D S v y := by
  let B := ⋃ x ∈ (N : Set X), (r.dec x : Set Z)
  have sub : B ⊆ P.body m := iUnion₂_subset (fun x hx => hr.decor x hx)
  have fin : B.Finite := N.finite_toSet.biUnion (fun x _ => (r.dec x).finite_toSet)
  have low : ∀ x ∈ N ∪ f, x < m := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (lower x) (fun e => lt_trans (hf e) (lower l hl))
  obtain ⟨s,ss,fs,n,b⟩ := V.basis nm em (N ∪ f) low B fin sub
  have ns : N ∈ FiniteParts (V.Xs s) := fun _ hx => n (Finset.mem_union_left _ hx)
  have f' : f ∈ FiniteParts (V.Xs s) := fun _ hx => n (Finset.mem_union_right _ hx)
  have rr : Stage.Bare N (V.Zs s) r :=
    ⟨hr.nodes,hr.tests,hr.outside,fun x hx _ e => b (mem_iUnion₂.mpr ⟨x,hx,e⟩)⟩
  have reps : V.reports D v y ⊆ S := by
    intro x hx
    exact cl s ss fs (Or.inr (mem_iUnion₂.mpr ⟨N,ns,mem_iUnion₂.mpr ⟨r,rr,
      mem_iUnion₂.mpr ⟨l,hl,mem_iUnion₂.mpr ⟨f,f',mem_iUnion₂.mpr ⟨(v,y),hy,hx⟩⟩⟩⟩⟩))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases e : x = ⊥
    · rw [e]; exact bot_lt_iff_ne_bot.mpr nm
    have name : F.name (V.node x) ∈ objects S :=
      reps (Or.inl (Or.inl ⟨x,hx,rfl⟩))
    have av := (V.available x e).1
    have low := F.internal_proj_below model av.1 name av.2.2.1.2
    have eq : F.proj (V.node x) (Order.succ i) = V.node x :=
      inter_eq_self_of_subset_left av.2.2.2.1
    rw [eq,← em] at low
    exact (V.below x m e nm).mpr low
  · intro x hx z hz
    exact (V.inside_z nm em z).mpr (reps
      (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨x,hx,mem_image_of_mem _ hz⟩))))
  · have h := (sel.good _ _ _ _ _ hy).2.2.2
    simp only [reports,h,↓reduceDIte] at reps
    exact ⟨h.choose,reps (Or.inr (mem_insert _ _)),
      reps (Or.inr (mem_insert_of_mem _ (mem_singleton _))),h.choose_spec⟩

theorem closed_model (nm : m ≠ ⊥) (em : V.node m = F.proj (objects S) (Order.succ i))
    (cl : V.Shuts D cuts sel S) (model : F.Model (objects S))
    (nil : P.body ⊥ = ∅) (inj : V.Distinct) :
    P.ClosedModel cuts sel m (V.Known D S) := by
  have bot : P.node ⊥ = ∅ := by ext; simp [P.proj,nil]
  refine ⟨bot ▸ countable_empty,?_,fun x _ => V.pred_count inj x,
    V.game_closed D cuts sel nm em cl,V.selector_closed D cuts sel nm em cl model⟩
  intro x _
  by_cases e : x = ⊥
  · rw [e,nil]; exact countable_empty
  exact V.body_count e

end
end Moore.Iteration.View
