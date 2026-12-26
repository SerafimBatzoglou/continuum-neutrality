import PaperII.CHFirstSpaces

/-! # Hulls under a fixed evaluation operation

Coding arbitrary functions of finite lists of points makes the hull
operation independent of a closure rule. Every given club requirement
can then be strengthened to one inherited by all countable expansions.
-/
namespace PaperII.CHFirst
open Set Moore.Iteration.Skolem
open HighPath (visit)
open scoped Classical
noncomputable section
variable {X D : Type}

abbrev Reader (D X : Type) := List D → X
abbrev Code (D X : Type) := Reader D X ↪ X

namespace Code
variable (C : Code D X) {M N : Set X} {E F : Set D}

def expand (M : Set X) (E : Set D) :=
  {x | ∃ f, C f ∈ M ∧ ∃ l, Uses E l ∧ f l = x}

theorem count (m : M.Countable) (e : E.Countable) : (expand C M E).Countable := by
  apply ((m.preimage C.injective).biUnion fun t _ => (tuples_small e).image t).mono
  rintro y ⟨t,k,l,u,v⟩
  exact mem_iUnion₂.mpr ⟨t,k,l,u,v⟩

theorem mono (m : M ⊆ N) (e : E ⊆ F) : expand C M E ⊆ expand C N F := by
  rintro _ ⟨g,k,l,u,v⟩
  exact ⟨g,m k,l,u.mono e,v⟩

def use : List (ℕ × Reader D X) → List D → List X
  | [],_ => []
  | (n,f) :: s,l => f (l.take n) :: use s (l.drop n)

def named (M : Set X) := {t : List (ℕ × Reader D X) | ∀ x ∈ t, C x.2 ∈ M}

theorem named_small (m : M.Countable) : (named C M).Countable :=
  by
    have w : (univ ×ˢ (C ⁻¹' M) : Set (ℕ × Reader D X)).Countable :=
      countable_univ.prod (m.preimage C.injective)
    apply (tuples_small w).mono
    intro _ k x l
    exact ⟨mem_univ _,k x l⟩

theorem use_all (l : List X) (k : Uses (expand C M E) l) :
    ∃ t ∈ named C M, ∃ z, Uses E z ∧ use t z = l := by
  induction l with
  | nil => exact ⟨[],by simp [named],[],by simp [Uses],rfl⟩
  | cons x l ih =>
    obtain ⟨t,m,z,u,v⟩ := ih fun _ h => k _ (List.mem_cons_of_mem _ h)
    obtain ⟨f,n,b,y,rfl⟩ := k x (List.mem_cons_self ..)
    refine ⟨(b.length,f) :: t,?_,b ++ z,y.append u,by rw [use,List.take_left,List.drop_left,v]⟩
    intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact n
    exact m _ h

theorem inherit_rule [Nonempty X] (r : Rule X) :
    Often fun M => ∀ E, Closed r (expand C M E) := by
  let d := Classical.arbitrary X
  choose f h using fun l => ((r l).property.insert d).exists_eq_range ⟨d,mem_insert _ _⟩
  have a := Often.finite (R := fun t M => ∀ n : ℕ, C (fun z => f (use t z) n) ∈ M)
    (named C) (fun _ k => named_small _ k) (by
      intro M t k
      exact ⟨(fun p : ℕ × Reader D X => C p.2) '' {x | x ∈ t},image_subset_iff.mpr (fun _ b => k _ b),
        t.finite_toSet.image _,fun _ m => mem_image_of_mem _ m⟩)
    (fun t => Often.count fun n => Often.include_one (C (fun z => f (use t z) n)))
  refine a.mono ?_
  intro M m E l u x y
  obtain ⟨t,b,z,q,rfl⟩ := use_all C l u
  obtain ⟨n,e⟩ := show x ∈ range (f (use t z)) from h _ ▸ mem_insert_of_mem _ y
  exact ⟨_,m _ b n,z,q,e⟩

theorem inherits [Nonempty X] {r : Set X → Prop} (h : Often r) :
    Often fun M => ∀ E, E.Countable → r (expand C M E) := by
  obtain ⟨f,k⟩ := h
  have a := Often.all (P := fun M : Set X => M.Countable) fun _ h => h
  exact (a.and (inherit_rule C f)).mono fun _ u E v => k _ (count C u.1 v) (u.2 E)

def iter (r : Set X → Prop) : ℕ → Set X → Prop
  | 0 => r
  | n+1 => fun M => ∀ E, E.Countable → iter r n (expand C M E)

def robust (r : Set X → Prop) (M : Set X) := ∀ n, iter C r n M

theorem often [Nonempty X] {r : Set X → Prop} (h : Often r) : Often (robust C r) := by
  apply Often.count
  intro n
  induction n with
  | zero => exact h
  | succ n u => exact inherits C u

theorem carried {r : Set X → Prop} (m : robust C r M) (e : E.Countable) :
    robust C r (expand C M E) := fun n => m (n+1) E e

end Code

end
end PaperII.CHFirst
