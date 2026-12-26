import Moore.Amalgamation
import Moore.Exact

/-!
Local dense sets on the chain forcing and their consequences.
We only use specified ground requirements, avoiding a quantifier over
all dense subsets in the universe of the final chain.
-/
namespace Moore.Successor
open Set Ordinal Cardinal Reading
open scoped Classical
noncomputable section

variable {X A C : Type} [PartialOrder X] [OrderBot X]
variable {E : Frame X A C} {q : Data X A C} {y : X}

def decorated (q : Data X A C) (p : X) (a : A) : Data X A C where
  nodes := q.nodes
  dec x := if x = p then insert a (q.dec x) else q.dec x
  tests := q.tests

theorem decoration_dense (h : Valid E q) (hy : y ∈ q.nodes) (ne : y ≠ ⊥)
    {a : A} (ha : a ∈ E.body y) :
    ∃ r, Valid E r ∧ Ext r q ∧ ∃ p ∈ r.nodes, p < y ∧ a ∈ r.dec p := by
  obtain ⟨p,hp,l,last⟩ := preceding h ne
  refine ⟨decorated q p a,⟨h.base,h.noTest,h.chain,?_,h.test⟩,
    ⟨Finset.Subset.refl _,?_,fun _ _ => Finset.Subset.refl _⟩,p,hp,l,by simp [decorated]⟩
  · intro x hx z hz xz
    by_cases e : x = p
    · subst x
      have yz : y ≤ z := (h.chain y hy z hz).elim id fun zy =>
        zy.eq_or_lt.elim (fun eq => eq.ge) (fun lt => (xz.not_ge (last z hz lt)).elim)
      simp only [decorated,ite_true,Finset.coe_insert]
      exact insert_subset (E.mono yz ha) (h.contain p hp z hz xz)
    · simpa [decorated,e] using h.contain x hx z hz xz
  · intro x _
    by_cases e : x = p <;> simp [decorated,e]

def tested (q : Data X A C) (p : X) (t : C) : Data X A C where
  nodes := q.nodes
  dec := q.dec
  tests x := if x = p then insert t (q.tests x) else q.tests x

theorem test_dense (h : Valid E q) (hy : y ∈ q.nodes) (ne : y ≠ ⊥)
    (height : X → I) (inc : StrictMono height)
    (mk : I → C)
    (vacuous : ∀ p x, height x ≤ height p → E.pass y (mk (height p)) x) :
    ∃ r, Valid E r ∧ Ext r q ∧ ∃ t < height y, mk t ∈ r.tests y := by
  obtain ⟨p,hp,l,last⟩ := preceding h ne
  let t := mk (height p)
  refine ⟨tested q y t,⟨h.base,by simp [tested,Ne.symm ne,h.noTest],h.chain,h.contain,?_⟩,
    ⟨Finset.Subset.refl _,fun _ _ => Finset.Subset.refl _,?_⟩,
    height p,inc l,by simp [tested,t]⟩
  · intro x hx z hz xz nx u hu
    by_cases e : z = y
    · subst z
      simp only [tested,ite_true,Finset.mem_insert] at hu
      rcases hu with rfl|hu
      · exact vacuous p x (inc.monotone (last x hx xz))
      · exact h.test x hx y hy xz nx _ hu
    · exact h.test x hx z hz xz nx u (by simpa [tested,e] using hu)
  · intro x _
    by_cases e : x = y <;> simp [tested,e]


structure Filtered (E : Frame X A C) (G : Set (Data X A C)) : Prop where
  good : ∀ q ∈ G, Valid E q
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, Ext r p ∧ Ext r q

def unionNodes (G : Set (Data X A C)) : Set X :=
  {x | x ≠ ⊥ ∧ ∃ q ∈ G, x ∈ q.nodes}

variable {G : Set (Data X A C)}

theorem Filtered.compare (h : Filtered E G) {x y : X}
    (hx : x ∈ unionNodes G) (hy : y ∈ unionNodes G) : x ≤ y ∨ y ≤ x := by
  obtain ⟨_,p,hp,xp⟩ := hx
  obtain ⟨_,q,hq,yq⟩ := hy
  obtain ⟨r,hr,u,v⟩ := h.directed p hp q hq
  exact (h.good _ hr).chain _ (u.nodes xp) _ (v.nodes yq)

/-- Enumerating an uncountable subset of the first uncountable ordinal. -/
theorem enumerate_set (s : Set I) (big : ¬s.Countable) :
    ∃ e : I ≃ ↥s, StrictMono e := by
  have eq : typeLT I = typeLT ↥s := by
    apply le_antisymm
    · refine (type_toType ω₁).le.trans ((ord_aleph 1).symm.le.trans (ord_le.mpr ?_))
      rw [show (typeLT ↥s).card = #↥s from card_type _]
      by_contra! h
      exact big (countable_coe_iff.mp (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp h)))
    · rw [type_le_iff']
      exact ⟨⟨⟨Subtype.val,Subtype.val_injective⟩,Iff.rfl⟩⟩
  obtain ⟨f⟩ := type_eq.mp eq
  exact ⟨f.toEquiv,fun _ _ a => f.map_rel_iff.mpr a⟩

theorem Filtered.enumerate (h : Filtered E G) (height : X → Ordinal.{0})
    (inc : StrictMono height)
    (below : ∀ x ∈ unionNodes G, height x < ω₁)
    (unbd : ∀ i : I, ∃ x ∈ unionNodes G, i.toOrd.val < height x) :
    ∃ f : I → X, StrictMono f ∧ range f = unionNodes G := by
  let j (x : unionNodes G) : I := ToType.mk ⟨height x.val,below x.val x.property⟩
  have large : ¬ (range j).Countable := by
    intro hh
    obtain ⟨i,hi⟩ := Reading.bound hh
    obtain ⟨x,hx,lt⟩ := unbd i
    have k := hi (j ⟨x,hx⟩) (mem_range_self _)
    have u := ToType.mk.symm.strictMono k
    simp only [j, OrderIso.symm_apply_apply] at u
    exact lt.not_ge u.le
  obtain ⟨e,he⟩ := enumerate_set _ large
  choose f hf using fun i => (e i).property
  have reflects (x y : unionNodes G) (a : j x ≤ j y) : x.val ≤ y.val := by
    have b : height x.val ≤ height y.val := by
      simpa [j] using ToType.mk.symm.monotone a
    exact (h.compare x.property y.property).elim id fun k =>
      k.eq_or_lt.elim (fun eq => eq.ge) (fun lt => (b.not_gt (inc lt)).elim)
  refine ⟨fun i => (f i).val,?_,Set.Subset.antisymm ?_ ?_⟩
  · intro i k lt
    have a : j (f i) < j (f k) := by rw [hf,hf]; exact he lt
    exact lt_of_le_of_ne (reflects _ _ a.le)
      (fun eq => a.ne (congrArg j (Subtype.ext eq)))
  · rintro _ ⟨i,rfl⟩
    exact (f i).property
  · intro x hx
    let t : unionNodes G := ⟨x,hx⟩
    obtain ⟨i,hi⟩ := e.surjective ⟨j t,mem_range_self t⟩
    have a : j (f i) = j t := by rw [hf,hi]
    exact ⟨i,le_antisymm (reflects _ _ a.le) (reflects _ _ a.ge)⟩

end
end Moore.Successor
