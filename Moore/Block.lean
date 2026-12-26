import Moore.Forest
import Continuum.Projection

/-!
A scheduled block. The index of a positive factor or negative component is
a pair (scheduled path, bit number). The product retains a separate front
factor for checking preservation of further finite products of trees.
-/
namespace Moore.Mixed.Block
open Set Branches
open Continuum (CCC Compatible Cohen)

structure Plan (T : Template) (Idx : Type) where
  schedule : Idx → Word
  path : Idx → Branch T.tree
  sides : ∀ i n d, T.AlongTree (path i) n d

variable {T : Template} {Idx P V : Type} (D : Plan T Idx)

abbrev pos (u : Idx × ℕ) := (D.sides u.1 u.2 (D.schedule u.1 u.2)).tree
abbrev neg (u : Idx × ℕ) := (D.sides u.1 u.2 (!(D.schedule u.1 u.2))).tree

abbrev Conditions (P V : Type) :=
  ((P × Positive (pos D)) × Color (Forest.sum (neg D))) × Cohen V Bool

variable [Preorder P]

theorem block_ccc (sp : ∀ u, Split (neg D u))
    (base : Positive.FiniteJoint (pos D) P (fun _ _ : Unit => True))
    (extra : ∀ u, Positive.FiniteJoint (pos D) P (Comp (neg D u))) :
    CCC (Conditions D P V) :=
  Forest.block_ccc sp base extra

/-- Keeping the ordinary block unchanged (with trivial front factor), one
can place a product of unused trees outside it in the chain condition. -/
theorem with_front (cc : CCC (Conditions D P V)) :
    CCC (P × Conditions D Unit V) := by
  apply FS.ccc_of_pair
  intro I inst f
  let g (i : I) : Conditions D P V :=
    ((((f i).1,(f i).2.1.1.2),(f i).2.1.2),(f i).2.2)
  obtain ⟨i,j,ne,r,le,le'⟩ := Fiber.ccc_pair cc g
  refine ⟨i,j,ne,(r.1.1.1,((((),r.1.1.2),r.1.2),r.2)),?_,?_⟩
  · exact ⟨le.1.1.1,⟨⟨⟨le_rfl,le.1.1.2⟩,le.1.2⟩,le.2⟩⟩
  · exact ⟨le'.1.1.1,⟨⟨⟨le_rfl,le'.1.1.2⟩,le'.1.2⟩,le'.2⟩⟩

/-- Node forcing on one tree, with extension as the stronger relation. -/
structure Node {X : Type} (_ : Tree X) where
  val : X

instance {X : Type} {U : Tree X} : PartialOrder (Node U) where
  le p q := U.rel q.val p.val
  le_refl _ := U.refl _
  le_trans _ _ _ h g := U.trans g h
  le_antisymm p q h g := by
    cases p
    cases q
    exact congrArg Node.mk (U.unique g (U.refl _) (le_antisymm (U.mono g) (U.mono h)))

/-- An ordinary chain condition on all finite products of distinct sides.
Distinctness refers to the scheduled coordinates. If independence is given
in terms of paths, injectivity of the schedule of paths suffices. -/
def Products (P : Type) [Preorder P] : Prop :=
  ∀ (J : Type) [Finite J] (u : J → Idx × ℕ) (b : J → Bool),
    Function.Injective (fun j => (u j,b j)) →
      CCC (P × ((j : J) → Node (D.sides (u j).1 (u j).2 (b j)).tree))

theorem block_ccc_of_products (sp : ∀ u, Split (neg D u)) (cc : Products D P) :
    CCC (Conditions D P V) := by
  apply block_ccc D sp
  · intro r hr I inst p x f
    let _ := hr.to_subtype
    have h := cc r Subtype.val (fun j => D.schedule j.val.1 j.val.2)
      (fun _ _ e => Subtype.ext (congrArg Prod.fst e))
    obtain ⟨i,j,ne,z,zi,zj⟩ := Fiber.ccc_pair h (fun i => (p i,fun k => ⟨f i k⟩))
    exact ⟨i,j,ne,⟨z.1,zi.1,zj.1⟩,trivial,fun k => below_common (zi.2 k) (zj.2 k)⟩
  · intro a r hr I inst p x f
    let _ := hr.to_subtype
    let u : Option r → Idx × ℕ
      | none => a
      | some k => k.val
    let b : Option r → Bool
      | none => !(D.schedule a.1 a.2)
      | some k => D.schedule k.val.1 k.val.2
    have inj : Function.Injective (fun j => (u j,b j)) := by
      rintro (_|k) (_|l) e
      · rfl
      · obtain ⟨e,d⟩ := Prod.mk.inj e
        change a = l.val at e
        change (!(D.schedule a.1 a.2)) = D.schedule l.val.1 l.val.2 at d
        simp [e] at d
      · obtain ⟨e,d⟩ := Prod.mk.inj e
        change k.val = a at e
        change D.schedule k.val.1 k.val.2 = !(D.schedule a.1 a.2) at d
        simp [e] at d
      · exact congrArg some (Subtype.ext (congrArg Prod.fst e))
    let g (i : I) : (k : Option r) → Node (D.sides (u k).1 (u k).2 (b k)).tree
      | none => ⟨x i⟩
      | some k => ⟨f i k⟩
    obtain ⟨i,j,ne,z,zi,zj⟩ := Fiber.ccc_pair (cc _ u b inj) (fun i => (p i,g i))
    exact ⟨i,j,ne,⟨z.1,zi.1,zj.1⟩,below_common (zi.2 none) (zj.2 none),
      fun k => below_common (zi.2 (some k)) (zj.2 (some k))⟩

omit [Preorder P] in
/-- The positive supports are finite but the node assignment is total.
Nonempty sides furnish arbitrary defaults outside the support. -/
theorem nonempty [Nonempty P] (root : ∀ u : Idx × ℕ, Nonempty (T.along (D.path u.1) u.2
    (D.schedule u.1 u.2))) : Nonempty (Conditions D P V) := by
  let p : Positive (pos D) := ⟨∅,finite_empty,fun u => Classical.choice (root u)⟩
  let q : Color (Forest.sum (neg D)) := ⟨∅,by simp [Wide.Valid]⟩
  exact ⟨((Classical.choice inferInstance,p),q),⊤⟩

/-- Refining the independent Cohen map leaves all other factors unchanged. -/
def cohen : Continuum.Projection (Conditions D P V) (Cohen V Bool) where
  proj p := p.2
  mono := fun _ _ h => h.2
  lift p q h := ⟨(p.1,q),⟨le_rfl,h⟩,le_rfl⟩

def heightSet (u : Idx × ℕ) (α : Level) : Set (Conditions D P V) :=
  {p | u ∈ p.1.1.2.supp ∧ α ≤ (pos D u).ht (p.1.1.2.val u)}

def colorSet (u : Idx × ℕ) (x : T.along (D.path u.1) u.2 (!(D.schedule u.1 u.2))) :
    Set (Conditions D P V) :=
  {p | ∃ n, (⟨u,x⟩,n) ∈ p.1.2.val}

theorem height_dense (h : Positive.Normal (pos D)) (u : Idx × ℕ) (α : Level)
    (p : Conditions D P V) : ∃ q ≤ p, q ∈ heightSet D u α := by
  obtain ⟨r,le,m⟩ := Positive.dense h p.1.1.2 u α
  exact ⟨(((p.1.1.1,r),p.1.2),p.2),⟨⟨⟨le_rfl,le⟩,le_rfl⟩,le_rfl⟩,m⟩

theorem height_down {u : Idx × ℕ} {α : Level} {p q : Conditions D P V}
    (hp : p ∈ heightSet D u α) (h : q ≤ p) : q ∈ heightSet D u α :=
  ⟨h.1.1.2.1 hp.1,hp.2.trans ((pos D u).mono (h.1.1.2.2 u hp.1))⟩

theorem color_dense (u : Idx × ℕ) (x : T.along (D.path u.1) u.2 (!(D.schedule u.1 u.2)))
    (p : Conditions D P V) : ∃ q ≤ p, q ∈ colorSet D u x := by
  obtain ⟨r,ok,le,m⟩ := Wide.assignment_dense p.1.2.ok (mem_univ ⟨u,x⟩)
  exact ⟨((p.1.1,⟨r,ok⟩),p.2),⟨⟨le_rfl,le⟩,le_rfl⟩,m⟩

theorem color_down {u : Idx × ℕ} {x : T.along (D.path u.1) u.2 (!(D.schedule u.1 u.2))}
    {p q : Conditions D P V} (hp : p ∈ colorSet D u x) (h : q ≤ p) :
    q ∈ colorSet D u x := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨n,h.1.2 hn⟩

structure Meets (G : Set (Conditions D P V)) : Prop where
  linked : ∀ p ∈ G, ∀ q ∈ G, Compatible p q
  height : ∀ u α, ∃ p ∈ G, p ∈ heightSet D u α
  color : ∀ u x, ∃ p ∈ G, p ∈ colorSet D u x

/-- Only pairwise compatibility is needed of the given family. -/
theorem generic {G : Set (Conditions D P V)} (h : Meets D G) (i : Idx) :
    Run.Block T (D.schedule i) := by
  let A := fun p : Conditions D P V => p.1.1.2
  let B := fun p : Conditions D P V => p.1.2
  refine ⟨D.path i,fun n => ⟨⟨D.sides i n (D.schedule i n),?_⟩,
    ⟨D.sides i n (!(D.schedule i n)),?_⟩⟩⟩
  · apply Positive.generic (T := pos D) (G := A '' G) _ (i,n)
    · intro α
      obtain ⟨p,hp,m⟩ := h.height (i,n) α
      exact ⟨A p,mem_image_of_mem A hp,m⟩
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      obtain ⟨r,pr,qr⟩ := h.linked p hp q hq
      exact ⟨A r,pr.1.1.2,qr.1.1.2⟩
  · apply Forest.generic (T := neg D) (G := B '' G) _ (i,n)
    · intro x
      obtain ⟨p,hp,m⟩ := h.color (i,n) x
      exact ⟨B p,mem_image_of_mem B hp,m⟩
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      obtain ⟨r,pr,qr⟩ := h.linked p hp q hq
      exact ⟨B r,pr.1.2,qr.1.2⟩

/-- The generic family need only meet specified ground dense open sets.
Both families of requirements are dense in the entire block. -/
theorem generic_of_ground {G : Set (Conditions D P V)}
    (dir : DirectedOn (· ≥ ·) G) (normal : Positive.Normal (pos D))
    (ground : Set (Set (Conditions D P V)))
    (heights : ∀ u α, heightSet D u α ∈ ground)
    (colors : ∀ u x, colorSet D u x ∈ ground)
    (gen : ∀ E ∈ ground, (∀ p, ∃ q ≤ p, q ∈ E) →
      (∀ p ∈ E, ∀ q ≤ p, q ∈ E) → ∃ p ∈ G, p ∈ E)
    (i : Idx) : Run.Block T (D.schedule i) := by
  refine generic D (G := G) ⟨?_,?_,?_⟩ i
  · intro p hp q hq
    obtain ⟨r,_,pr,qr⟩ := dir p hp q hq
    exact ⟨r,pr,qr⟩
  · exact fun u α => gen _ (heights u α) (height_dense D normal u α)
      (fun _ hp _ h => height_down D hp h)
  · exact fun u x => gen _ (colors u x) (color_dense D u x)
      (fun _ hp _ h => color_down D hp h)

theorem records {G : Set (Conditions D P V)} (h : Meets D G) (i : Idx) :
    ∃ p, Tuple.tables.writes T.key p (D.schedule i) :=
  Run.records _ _ (generic D h i)

end Moore.Mixed.Block
