import Moore.Template
import Moore.Chart
import Moore.HReading
import Moore.ReadingPsi

/-!
# The path and its two side certificates in the small sorts

The four lookup predicates are parameters. The six existential graphs
use finite products of ω₁ and ω. One path serves every bit. The checks
of the two side trees at bit n use n as a graph argument. No function
choice occurs inside the checks.
-/

namespace Moore.PathCheck

open Moore.Branches Moore.Syntax
open Set
noncomputable section

structure Lookup where
  domain : Level → Prop
  order : Rel
  stored : Level → ℕ → Bool → Level → Prop
  edge : Level → ℕ → Bool → Rel

def lookup (K : Key) : Lookup where
  domain s := Tuple.tables.domain s ∈ K
  order s t := Tuple.tables.order s t ∈ K
  stored s n d v := Tuple.tables.stored s n d v ∈ K
  edge s n d v w := Tuple.tables.edge s n d v w ∈ K

/-- Ignore off-domain entries. Add the diagonal on the domain.
These conventions apply even to keys with arbitrary extra bits. -/
def orderOn (D : Set Level) (R : Rel) : Rel :=
  fun x y => x ∈ D ∧ y ∈ D ∧ (x = y ∨ R x y)

def Row (R Ht : Rel) (P : Set Level) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, R x y ∨ R y x) ∧ ∀ j, ∃ y ∈ P, Ht y j

def Paint (R : Rel) (F : Level → ℕ → Prop) : Prop :=
  (∀ x, R x x → ∃ m, F x m) ∧ ∀ x y m, R x y → F x m → F y m → x = y

def PathTest (D : Set Level) (R Ht : Rel) (P : Set Level) : Prop :=
  Chart.Valid (orderOn D R) Ht ∧ Row (orderOn D R) Ht P

def SpecialTest (D : Set Level) (R Ht : Rel) (F : Level → ℕ → Prop) : Prop :=
  Chart.Valid (orderOn D R) Ht ∧ Paint (orderOn D R) F

structure Graphs where
  height : Rel
  path : Set Level
  pos : ℕ → Rel
  neg : ℕ → Rel
  branch : ℕ → Set Level
  color : ℕ → Level → ℕ → Prop

def Lookup.nodes (K : Lookup) (P : Set Level) (n : ℕ) (d : Bool) : Set Level :=
  {x | ∃ s ∈ P, K.stored s n d x}

def Lookup.edges (K : Lookup) (P : Set Level) (n : ℕ) (d : Bool) : Rel :=
  fun x y => ∃ s ∈ P, K.edge s n d x y

def Graphs.Side (g : Graphs) (K : Lookup) (n : ℕ) (d : Bool) : Prop :=
  PathTest (K.nodes g.path n d) (K.edges g.path n d) (g.pos n) (g.branch n) ∧
  SpecialTest (K.nodes g.path n (!d)) (K.edges g.path n (!d)) (g.neg n) (g.color n)

/-- Only the two Boolean constants are used. The bit input can be a
unary membership predicate on ω. -/
def Graphs.Valid (g : Graphs) (K : Lookup) (bit : ℕ → Prop) : Prop :=
  PathTest {s | K.domain s} K.order g.height g.path ∧
  ∀ n, (bit n → g.Side K n true) ∧ (¬bit n → g.Side K n false)

variable {D : Set Level} {R Ht : Rel} {P : Set Level}

def Agrees (R : Rel) (T : Tree D) :=
  ∀ x y, T.rel x y ↔ x = y ∨ R x.val y.val

theorem domain_iff (x : Level) : orderOn D R x x ↔ x ∈ D :=
  ⟨fun m => m.1,fun m => ⟨m,m,Or.inl rfl⟩⟩

theorem Agrees.rel {T : Tree D} (a : Agrees R T) (x y : D) :
    T.rel x y ↔ orderOn D R x.val y.val := by
  rw [a x y]
  exact ⟨fun h => ⟨x.property,y.property,h.imp_left (congrArg Subtype.val)⟩,
    fun h => h.2.2.imp_left Subtype.ext⟩

theorem read_tree (h : Chart.Valid (orderOn D R) Ht) :
    ∃ T : Tree D, Agrees R T ∧ ∀ x : D, ∀ i, Ht x i ↔ T.ht x = i := by
  have eq : Chart.D (orderOn D R) = D := Set.ext domain_iff
  obtain ⟨U,rep⟩ := Chart.realizes h
  have change (A : Set Level) (e : Chart.D (orderOn D R) = A) :
      ∃ T : Tree A, (∀ x y, T.rel x y ↔ orderOn D R x y) ∧
        ∀ x : A, ∀ i, Ht x i ↔ T.ht x = i := by
    subst A
    exact ⟨U,rep⟩
  obtain ⟨T,r,t⟩ := change D eq
  refine ⟨T,?_,t⟩
  intro x y
  rw [r]
  exact ⟨fun h => h.2.2.imp_left Subtype.ext,fun h =>
    ⟨x.property,y.property,h.imp_left (congrArg Subtype.val)⟩⟩

theorem make_tree {T : Tree D} (a : Agrees R T) :
    ∃ Ht, Chart.Valid (orderOn D R) Ht ∧ ∀ x : D, ∀ i, Ht x i ↔ T.ht x = i := by
  let H : Rel := fun x i => ∃ m : x ∈ D, T.ht ⟨x,m⟩ = i
  have th (x : D) (i) : H x i ↔ T.ht x = i :=
    ⟨fun ⟨_,e⟩ => e,fun e => ⟨x.property,e⟩⟩
  refine ⟨H,⟨?_,?_,?_,?_,?_,?_,?_⟩,th⟩
  · intro x y h
    exact ⟨(domain_iff x).mpr h.1,(domain_iff y).mpr h.2.1⟩
  · intro x h
    exact ⟨_,h.1,rfl⟩
  · rintro x i j _ ⟨_,e⟩ ⟨_,k⟩
    exact e.symm.trans k
  · intro x y z h k
    exact (a.rel ⟨x,h.1⟩ ⟨z,k.2.1⟩).mp
      (T.trans ((a.rel _ ⟨y,k.1⟩).mpr h) ((a.rel _ _).mpr k))
  · rintro x y i j h ⟨m,rfl⟩ ⟨n,rfl⟩
    exact (T.mono ((a.rel ⟨x,m⟩ ⟨y,n⟩).mpr h)).not_gt
  · rintro y i j _ ⟨m,rfl⟩ le
    obtain ⟨x,r,t⟩ := T.pred ⟨y,m⟩ i (le_of_not_gt le)
    exact ⟨x,(a.rel _ _).mp r,x.property,t⟩
  · rintro x y z i h k ⟨m,e⟩ ⟨n,u⟩
    exact congrArg Subtype.val (T.unique ((a.rel ⟨x,m⟩ ⟨z,h.2.1⟩).mpr h)
      ((a.rel ⟨y,n⟩ _).mpr k) (e.trans u.symm))

theorem read_path (h : PathTest D R Ht P) :
    ∃ T : Tree D, Agrees R T ∧ ∃ B : Branch T, P = range (fun i => (B.node i).val) := by
  obtain ⟨T,a,t⟩ := read_tree h.1
  have dom (u) (m : u ∈ P) : u ∈ D := (h.2.1 u m u m).elim (fun r => r.1) (fun r => r.1)
  choose x hx ht using h.2.2
  let b (i) : D := ⟨x i,dom _ (hx i)⟩
  have height (i) : T.ht (b i) = i := (t _ _).mp (ht i)
  have cmp (u v : D) (m : u.val ∈ P) (n : v.val ∈ P) (le : T.ht u ≤ T.ht v) :
      T.rel u v := by
    rcases h.2.1 _ m _ n with k|k
    · exact (a.rel u v).mpr k
    have rev := (a.rel v u).mpr k
    have eq := T.unique (T.refl u) rev (le_antisymm le (T.mono rev))
    rw [eq]
    exact T.refl _
  let B : Branch T := ⟨b,height,fun {i j} le =>
    cmp (b i) (b j) (hx _) (hx _) (by rw [height,height]; exact le)⟩
  refine ⟨T,a,B,?_⟩
  ext z
  constructor
  · intro m
    let y : D := ⟨z,dom z m⟩
    have eq := T.unique (cmp (b (T.ht y)) y (hx _) m (height _).le)
      (T.refl y) (height _)
    exact ⟨T.ht y,congrArg Subtype.val eq⟩
  · rintro ⟨i,rfl⟩
    exact hx i

theorem make_path {T : Tree D} (a : Agrees R T) (B : Branch T) :
    ∃ Ht, PathTest D R Ht (range (fun i => (B.node i).val)) := by
  obtain ⟨H,h,t⟩ := make_tree a
  refine ⟨H,h,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact (le_total i j).imp (fun l => (a.rel _ _).mp (B.chain l))
      (fun l => (a.rel _ _).mp (B.chain l))
  · exact fun i => ⟨_,mem_range_self i,(t _ _).mpr (B.height i)⟩

theorem read_special {F : Level → ℕ → Prop} (h : SpecialTest D R Ht F) :
    ∃ T : Tree D, Agrees R T ∧ Special T := by
  obtain ⟨T,a,_⟩ := read_tree h.1
  choose f hf using fun x : D => h.2.1 _ ((domain_iff _).mpr x.property)
  refine ⟨T,a,f,?_⟩
  intro x y _ _ xy eq
  exact Subtype.ext (h.2.2 _ _ _ ((a.rel _ _).mp xy) (hf x) (by rw [eq]; exact hf y))

theorem make_special {T : Tree D} (a : Agrees R T) (s : Special T) :
    ∃ Ht F, SpecialTest D R Ht F := by
  obtain ⟨H,h,_⟩ := make_tree a
  obtain ⟨f,hf⟩ := s
  let F (x : Level) (n : ℕ) := ∃ m : x ∈ D, f ⟨x,m⟩ = n
  refine ⟨H,F,h,fun x hx => ⟨_,hx.1,rfl⟩,?_⟩
  rintro x y m u ⟨hx,e⟩ ⟨hy,k⟩
  exact congrArg Subtype.val (hf (mem_univ _) (mem_univ _)
    ((a.rel ⟨x,hx⟩ ⟨y,hy⟩).mpr u) (e.trans k.symm))

variable {K : Key} {r : Moore.Word}

theorem writes_iff_graphs (K : Key) (r : Moore.Word) :
    (∃ p, Tuple.tables.writes K p r) ↔
      ∃ g : Graphs, g.Valid (lookup K) (fun n => r n = true) := by
  constructor
  · rintro ⟨⟨P,T,a,B,e⟩,good⟩
    have path : ∃ H, PathTest {s | (lookup K).domain s} (lookup K).order H P := by
      rw [e]
      exact make_path (R := (lookup K).order) a B
    obtain ⟨H,h⟩ := path
    have each (n : ℕ) : ∃ u v A F,
        PathTest ((lookup K).nodes P n (r n)) ((lookup K).edges P n (r n)) u A ∧
        SpecialTest ((lookup K).nodes P n (!(r n))) ((lookup K).edges P n (!(r n))) v F := by
      obtain ⟨⟨U,hu,⟨C⟩⟩,⟨V,hv,s⟩⟩ := good n
      obtain ⟨u,m⟩ := make_path (R := (lookup K).edges P n (r n)) hu C
      obtain ⟨v,F,k⟩ := make_special (R := (lookup K).edges P n (!(r n))) hv s
      exact ⟨u,v,_,F,m,k⟩
    choose u v A F check using each
    let g : Graphs := ⟨H,P,u,v,A,F⟩
    refine ⟨g,h,?_⟩
    intro n
    have yes : g.Side (lookup K) n (r n) := check n
    exact ⟨fun l => l ▸ yes,fun l => (Bool.eq_false_iff.mpr l) ▸ yes⟩
  · rintro ⟨g,index,sides⟩
    obtain ⟨T,a,B,e⟩ := read_path index
    have path : g.path ∈ Tuple.tables.Paths K := ⟨T,a,B,e⟩
    refine ⟨⟨g.path,path⟩,?_⟩
    intro n
    have ok : g.Side (lookup K) n (r n) := by
      cases e : r n with
      | true => exact (sides n).1 e
      | false => exact (sides n).2 (by simp [e])
    obtain ⟨U,hu,C,_⟩ := read_path ok.1
    exact ⟨⟨U,hu,⟨C⟩⟩,read_special ok.2⟩


/-- Each field is one existential variable over H(ω₂). -/
structure Witness where
  height : H
  path : H
  pos : H
  neg : H
  branch : H
  color : H

open Reading.Check (Repr keyOf wordOf)
local infixr:60 " ⊗ᵣ " => Repr.prod
local notation "Iᵣ" => Repr.levels
local notation "Nᵣ" => Repr.naturals

def Witness.graphs (w : Witness) : Graphs where
  height x j := (Iᵣ ⊗ᵣ Iᵣ).memRel w.height (x,j)
  path := {s | Repr.levels.memRel w.path s}
  pos n x j := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).memRel w.pos (n,x,j)
  neg n x j := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).memRel w.neg (n,x,j)
  branch n := {x | (Nᵣ ⊗ᵣ Iᵣ).memRel w.branch (n,x)}
  color n x m := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Nᵣ).memRel w.color (n,x,m)

theorem graphs_onto : Function.Surjective Witness.graphs := by
  intro g
  obtain ⟨h,hh⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => g.height t.1 t.2)
  obtain ⟨p,hp⟩ := Repr.levels.represent (fun s => s ∈ g.path)
  obtain ⟨a,ha⟩ := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).represent (fun t => g.pos t.1 t.2.1 t.2.2)
  obtain ⟨b,hb⟩ := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).represent (fun t => g.neg t.1 t.2.1 t.2.2)
  obtain ⟨c,hc⟩ := (Nᵣ ⊗ᵣ Iᵣ).represent (fun t => t.2 ∈ g.branch t.1)
  obtain ⟨f,hf⟩ := (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Nᵣ).represent (fun t => g.color t.1 t.2.1 t.2.2)
  refine ⟨⟨h,p,a,b,c,f⟩,?_⟩
  cases g
  simp only [Witness.graphs,Graphs.mk.injEq]
  exact ⟨funext fun x => funext fun j => propext (hh (x,j)),Set.ext hp,
    funext fun n => funext fun x => funext fun j => propext (ha (n,x,j)),
    funext fun n => funext fun x => funext fun j => propext (hb (n,x,j)),
    funext fun n => Set.ext fun x => hc (n,x),
    funext fun n => funext fun x => funext fun m => propext (hf (n,x,m))⟩

def bits (z : H) : ℕ → Prop := Repr.naturals.memRel z

@[simp] theorem wordOf_true (z : H) (n : ℕ) : wordOf z n = true ↔ bits z n := by
  simp [wordOf,bits]

theorem writes_iff_witness (K : Key) (r : Moore.Word) (bit : ℕ → Prop)
    (test : ∀ n, bit n ↔ r n = true) :
    (∃ p, Tuple.tables.writes K p r) ↔ ∃ w : Witness, w.graphs.Valid (lookup K) bit := by
  have e : bit = (fun n => r n = true) := funext fun n => propext (test n)
  rw [e,writes_iff_graphs]
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨w,rfl⟩ := graphs_onto g
    exact ⟨w,hg⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.graphs,hw⟩

theorem writes_iff_H (d z : H) :
    (∃ p, Tuple.tables.writes (keyOf d) p (wordOf z)) ↔
      ∃ w : Witness, w.graphs.Valid (lookup (keyOf d)) (bits z) :=
  writes_iff_witness _ _ _ (fun n => (wordOf_true z n).symm)

/-- An alternative implementation of the lookup predicates is usable
once its four values have been verified against the ordinal fields. -/
theorem writes_iff_lookup (d z : H) (K : Lookup) (e : K = lookup (keyOf d)) :
    (∃ p, Tuple.tables.writes (keyOf d) p (wordOf z)) ↔
      ∃ w : Witness, w.graphs.Valid K (bits z) := by
  rw [e,writes_iff_H]

/-- The ladder and path tests use exactly the same existential key.
Here only the four lookups depend on the implementation of the ordinal
tuple ranking. -/
def Combined (get : H → Lookup) : Prop :=
  ∀ t z : H, Reading.Check.IsTable (Reading.Check.tableOf t) →
    ∃ (i : Address) (d : H) (v : Reading.Check.Witness) (w : Witness),
      Reading.Check.ReadingAt t i d v ∧ w.graphs.Valid (get d) (bits z)

theorem combined_iff (get : H → Lookup) (correct : ∀ d, get d = lookup (keyOf d)) :
    FixedPsi ↔ Combined get := by
  rw [FixedPsi,Reading.Check.psi_iff]
  constructor
  · intro check t z good
    obtain ⟨i,d,v,scan,written⟩ := check t z good
    obtain ⟨w,h⟩ := (writes_iff_lookup d z _ (correct d)).mp written
    exact ⟨i,d,v,w,scan,h⟩
  · intro check t z good
    obtain ⟨i,d,v,w,scan,h⟩ := check t z good
    exact ⟨i,d,v,scan,(writes_iff_lookup d z _ (correct d)).mpr ⟨w,h⟩⟩

theorem fixed_iff : FixedPsi ↔ Combined (fun d => lookup (keyOf d)) :=
  combined_iff _ (fun _ => rfl)

end
end Moore.PathCheck
