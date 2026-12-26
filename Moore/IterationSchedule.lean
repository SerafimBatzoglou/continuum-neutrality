import Moore.IterationContinuum
import Continuum.BooleanProjections

/-!
# Simultaneous scheduling of reals and ladder names

Boolean ladders use graphs of sequences on the countable limit ordinals.
We verify that after moving a table to a prefix its totality, strict
increase and cofinality are still forced by the top condition, so it
qualifies as a label there.
-/

namespace Moore.Iteration
open Moore.Traces Set Cardinal
open Continuum (Index Value)
open Continuum.Iteration.ListName (prod option)
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {θ τ : Cardinal.{0}} {α β : O}

open Continuum.BooleanTest (pull pull_join)
variable {F : Language A L W B} {P : Type} [Preorder P]

abbrev Mu := Index ℵ₁
abbrev Addresses := Mu × ℕ × Mu
abbrev Table (P : Type) [Preorder P] := Addresses → Value P

theorem table_size : #Addresses ≤ ℵ₁ :=
  prod aleph0_lt_aleph_one.le (mk_ord_toType _).le
    (prod aleph0_lt_aleph_one.le (mk_nat.le.trans aleph0_lt_aleph_one.le)
      (mk_ord_toType _).le)

/-- Boolean graph clauses for a ladder system, with no conditions
on the irrelevant nonlimit rows. -/
def Ladder (C : Table P) : Prop :=
  ∀ δ : Mu, Order.IsSuccLimit δ.toOrd.val → ∀ p : P,
    (∀ n, (⨆ i, C (δ,n,i)).atCond p) ∧
    (∀ n i j, (C (δ,n,i)).atCond p → (C (δ,n,j)).atCond p → i = j) ∧
    (∀ n i, (C (δ,n,i)).atCond p → i < δ) ∧
    (∀ n m, n < m → ∀ i j, (C (δ,n,i)).atCond p → (C (δ,m,j)).atCond p → i < j) ∧
    ∀ b < δ, (⨆ n, ⨆ i : Ici b, C (δ,n,i.val)).atCond p

variable {T : Presentation F α} {R : Presentation F β}

/-- Every prefix condition is the projection of a top condition up
to equivalence of the finite generating families. -/
theorem Restriction.onto (π : Restriction T R) (hb : β ≤ α) (q : Cond F R) :
    ∃ p, π.map.proj p ≤ q ∧ q ≤ π.map.proj p := by
  obtain ⟨p,e⟩ := T.cover (include_prefix F hb q.good)
  have h := π.down p
  have k := π.up p
  rw [e] at h k
  exact ⟨p,h,k⟩

theorem reflect_ladder (π : Restriction T R) (hb : β ≤ α)
    {C : Table (Cond F T)} {D : Table (Cond F R)} (hc : Ladder C)
    (eq : ∀ t p, (C t).atCond p ↔ (D t).atCond (π.map.proj p)) : Ladder D := by
  have same (t) : pull π.map (D t) = C t := Value.ext (fun p => (eq t p).symm)
  intro δ lim q
  obtain ⟨p,hp,hq⟩ := π.onto hb q
  obtain ⟨total,single,below,inc,cof⟩ := hc δ lim p
  have atp (t) (h : (D t).atCond q) := (eq t p).mpr ((D t).down hp h)
  refine ⟨?_,fun _ _ _ u v => single _ _ _ (atp _ u) (atp _ v),
    fun _ _ h => below _ _ (atp _ h),fun _ _ lt _ _ u v => inc _ _ lt _ _ (atp _ u) (atp _ v),?_⟩
  · intro n
    apply Value.down _ hq
    change (pull π.map (⨆ i, D (δ,n,i))).atCond p
    simp only [pull_join,same]
    exact total n
  · intro b lt
    apply Value.down _ hq
    change (pull π.map (⨆ n, ⨆ i : Ici b, D (δ,n,i.val))).atCond p
    simp only [pull_join,same]
    exact cof b lt

theorem prefixes (hF : Persistent F) (reg : θ.IsRegular) (lt : ℵ₁ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (live : Nonvacuous F θ.ord)
    (heights : CountableHeights F θ.ord)
    (levels : ∀ k < θ.ord, Lists τ (F.H k)) (labels : Lists τ (Set.univ : Set L))
    (chain : ∀ i : Index θ, CC F i.toOrd.val θ) :
    ∃ R : ∀ i : Index θ, Presentation F i.toOrd.val, ∀ i, #(Cond F (R i)) ≤ τ := by
  choose R size _ using fun i : Index θ =>
    alphabet reg (aleph0_lt_aleph_one.trans lt) le pow (shape_bounds hF lt live heights)
      levels labels hF i.toOrd.property.le (chain i)
  exact ⟨R,size⟩


/-- The path allocation and both books can be fixed uniformly.
The stage can be any index above the common bound. A catalogue slot
is usable for tests precisely when its table satisfies `Ladder`. -/
theorem schedule_pair {Path : Type} (paths : τ ≤ #Path)
    (reg : θ.IsRegular) (lt : ℵ₁ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (cc : CC F θ.ord θ)
    (T : Presentation F θ.ord)
    (R : ∀ i : Index θ, Presentation F i.toOrd.val)
    (sz : ∀ i, #(Cond F (R i)) ≤ τ)
    (chain : ∀ i : Index θ, CC F i.toOrd.val θ) :
    ∃ (slot : Index θ × Index τ ↪ Path)
      (book : ∀ j : Index θ, Index τ → ℕ → Value (Cond F (R j)))
      (catalog : ∀ j : Index θ, Index τ → Table (Cond F (R j))),
    ∀ (r : ℕ → Value (Cond F T)) (C : Table (Cond F T)), Ladder C →
      ∃ b < θ.ord, ∀ j : Index θ, b ≤ j.toOrd.val →
        ∀ π : Restriction T (R j), ∃ (path : Path) (k l : Index τ),
          slot (j,k) = path ∧ Ladder (catalog j l) ∧
          (∀ i p, (r i).atCond p ↔ (book j k i).atCond (π.map.proj p)) ∧
          (∀ t p, (C t).atCond p ↔ (catalog j l t).atCond (π.map.proj p)) := by
  have inf := aleph0_lt_aleph_one.trans lt
  obtain ⟨slot,book,hb⟩ := schedule (T := T) paths reg inf le pow cc R sz chain
    (mk_nat.trans_lt inf)
  have catalogs (i : Index θ) :
      ∃ g : Index τ → Table (Cond F (R i)), Function.Surjective g := by
    have h := names_bound (inf.le.trans le) le pow (sz i) ((R i).chain (chain i))
      (table_size.trans_lt lt)
    obtain ⟨e⟩ := (le_def _ _).mp (h.trans (mk_ord_toType _).ge)
    exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩
  choose catalog onto using catalogs
  refine ⟨slot,book,catalog,?_⟩
  intro r C hc
  obtain ⟨a,ha,hr⟩ := hb r
  obtain ⟨b,hb,hc'⟩ := name_local reg inf cc (table_size.trans_lt lt) C
  refine ⟨max a b,max_lt ha hb,?_⟩
  intro j h π
  obtain ⟨k,path,e,bit⟩ := hr j ((max_le_iff.mp h).1) π
  obtain ⟨D,table⟩ := hc' _ (max_le_iff.mp h).2 j.toOrd.property.le _ π
  obtain ⟨l,rfl⟩ := onto _ D
  exact ⟨path,k,l,e,reflect_ladder π j.toOrd.property.le hc table,bit,table⟩

/-- Equality of the readings on a filter and its projected filter.
This step only uses the definition of projection and can be applied
to the reals and the table entries from the preceding theorem. -/
theorem evaluate {I : Type} (π : Restriction T R)
    (G : Set (Cond F T)) {r : I → Value (Cond F T)} {s : I → Value (Cond F R)}
    (eq : ∀ i p, (r i).atCond p ↔ (s i).atCond (π.map.proj p)) (i : I) :
    (∃ p ∈ G, (r i).atCond p) ↔
      ∃ q ∈ π.map.proj '' G, (s i).atCond q := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨_,mem_image_of_mem _ hp,(eq i p).mp h⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,h⟩
    exact ⟨_,hp,(eq i p).mpr h⟩

end
end Moore.Iteration


