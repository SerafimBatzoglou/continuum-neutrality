import Continuum.NiceNames

/-!
# Picking finitely many alternatives over a ccc prefix

A maximal family consists of pairs (q,E). The intended reading is that
q makes E large in a uniform ultrafilter on the indices i with pᵢ in
the generic filter. We use only the finite intersection requirement on
these pairs, stated in terms of ground conditions. No generic extension
or transfer principle is an input to this proof.
-/

namespace Moore.Fiber

open Set Continuum

variable {P I : Type} [Preorder P]

theorem ccc_pair (cc : CCC P) {A : Type} (f : A → P) [Uncountable A] :
    ∃ i j, i ≠ j ∧ Compatible (f i) (f j) := by
  by_contra! h
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact h i j hn ⟨_,le_rfl,he.le⟩
  apply not_countable_univ (α := A)
  apply countable_of_injective_of_countable_image inj.injOn
  apply cc
  rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ ne
  exact h i j (fun e => ne (congrArg f e))

theorem subtype_uncountable {A : Type} {s : Set A} (h : ¬s.Countable) :
    Uncountable s := not_countable_iff.mp (fun hc => h (countable_coe_iff.mp hc))

def Large (p : I → P) (b : P) : Prop :=
  ∀ q ≤ b, ¬{i | Compatible q (p i)}.Countable

theorem large_cone [Uncountable I] (cc : CCC P) (p : I → P) :
    ∃ b, Large p b := by
  let D := {q | {i | Compatible q (p i)}.Countable}
  obtain ⟨T,ht,ha,hm⟩ := antichain D
  by_contra hn
  have covered : (⋃ q ∈ T, {i | Compatible q (p i)}).Countable :=
    (cc _ ha).biUnion fun _ h => ht h
  apply not_countable_univ (α := I)
  apply covered.mono
  intro i _
  have no : ¬Large p (p i) := fun h => hn ⟨_,h⟩
  unfold Large at no
  push Not at no
  obtain ⟨q,hq,h⟩ := no
  obtain ⟨t,th,r,u,v⟩ := hm q h
  exact mem_iUnion₂.mpr ⟨t,th,r,v,u.trans hq⟩

abbrev Event (I P : Type) := I → P → Prop
abbrev Family (I P : Type) := Set (P × Event I P)

def Centered (p : I → P) (b : P) (F : Family I P) : Prop :=
  ∀ (K : Family I P), K.Finite → K ⊆ F → ∀ q ≤ b, (∀ z ∈ K, q ≤ z.1) →
    ∀ C : Set I, C.Countable → ∃ l ∉ C, ∃ s ≤ q, s ≤ p l ∧ ∀ z ∈ K, ∀ t ≤ s, z.2 l t

theorem centered_maximal {p : I → P} {b : P} (hb : Large p b) :
    ∃ F : Family I P, Centered p b F ∧
      ∀ z, Centered p b (insert z F) → z ∈ F := by
  let Y := {F | Centered p b F}
  have nil : ∅ ∈ Y := by
    intro K _ hK q hq _ C hc
    by_contra! h
    apply hb q hq
    apply hc.mono
    rintro i ⟨s,u,v⟩
    by_contra hi
    obtain ⟨z,hz,_⟩ := h i hi s u v
    exact hK hz
  have upper : ∀ c ⊆ Y, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ F ∈ Y, ∀ G ∈ c, G ⊆ F := by
    intro c hc hlin hne
    refine ⟨⋃₀ c, ?_, fun _ h => subset_sUnion_of_mem h⟩
    intro K hk sub
    have contained : ∃ G ∈ c, K ⊆ G := by
      induction K,hk using Set.Finite.induction_on with
      | empty =>
        obtain ⟨G,hG⟩ := hne
        exact ⟨G,hG,empty_subset _⟩
      | @insert z K _ _ ih =>
        obtain ⟨G,hG,hz⟩ := mem_sUnion.mp (sub (mem_insert _ _))
        obtain ⟨H,hH,hK⟩ := ih ((subset_insert _ _).trans sub)
        obtain ⟨A,hA,hg,hh⟩ := hlin.directedOn G hG H hH
        exact ⟨A,hA,insert_subset_iff.mpr ⟨hg hz,hK.trans hh⟩⟩
    obtain ⟨G,hG,inc⟩ := contained
    exact hc hG K hk inc
  obtain ⟨F,_,hf,hmax⟩ := zorn_subset_nonempty Y upper _ nil
  exact ⟨F,hf,fun z hz => hmax hz (subset_insert _ _) (mem_insert _ _)⟩

private theorem obstruction {p : I → P} {b : P} {F : Family I P}
    (hf : Centered p b F) (q : P) (e : Event I P)
    (down : ∀ l r s, s ≤ r → e l r → e l s)
    (h : ¬Centered p b (insert (q,e) F)) :
    ∃ (K : Family I P), K.Finite ∧ K ⊆ F ∧ ∃ r ≤ q, (∀ z ∈ K, r ≤ z.1) ∧
      ∃ C : Set I, C.Countable ∧ ∀ l ∉ C, ∀ s ≤ r, s ≤ p l →
        (∀ z ∈ K, ∀ t ≤ s, z.2 l t) → ¬e l s := by
  unfold Centered at h
  push Not at h
  obtain ⟨K,hk,sub,r,hr,hle,C,hc,bad⟩ := h
  have mem : (q,e) ∈ K := by
    by_contra no
    have inc : K ⊆ F := fun z hz => (sub hz).resolve_left fun he => no (he ▸ hz)
    obtain ⟨l,hl,s,u,v,good⟩ := hf K hk inc r hr hle C hc
    obtain ⟨z,hz,t,ht,ng⟩ := bad l hl s u v
    exact ng (good _ hz t ht)
  refine ⟨K ∩ F,hk.inter_of_left _,inter_subset_right,r,hle _ mem,
    fun _ hz => hle _ hz.1,C,hc,?_⟩
  intro l hl s u v hs he
  obtain ⟨z,hz,t,ht,ng⟩ := bad l hl s u v
  rcases sub hz with rfl|h
  · exact ng (down l s t ht he)
  · exact ng (hs _ ⟨hz,h⟩ t ht)

/-- Finite covers of a large family contain a large piece on some stronger
condition. The hypothesis allows a countable exceptional set. -/
theorem choose_event {p : I → P} {b : P} {F : Family I P}
    (hf : Centered p b F) (hmax : ∀ z, Centered p b (insert z F) → z ∈ F)
    {q : P} (hq : q ≤ b) {J : Type} (E : J → Event I P) (K : Set J) (hk : K.Finite)
    (B : Set I) (hb : B.Countable)
    (cover : ∀ l ∉ B, ∀ r ≤ q, r ≤ p l → ∃ s ≤ r, ∃ k ∈ K, E k l s)
    (down : ∀ k l r s, s ≤ r → E k l r → E k l s) :
    ∃ r ≤ q, ∃ k ∈ K, (r,E k) ∈ F := by
  by_contra! no
  have block : ∃ (H : Family I P), H.Finite ∧ H ⊆ F ∧ ∃ r ≤ q, (∀ z ∈ H, r ≤ z.1) ∧
      ∃ C : Set I, C.Countable ∧ ∀ l ∉ C, ∀ s ≤ r, s ≤ p l →
        (∀ z ∈ H, ∀ t ≤ s, z.2 l t) → ∀ k ∈ K, ¬E k l s := by
    clear cover
    induction K,hk using Set.Finite.induction_on with
    | empty => exact ⟨∅,finite_empty,empty_subset _,q,le_rfl,by simp,∅,countable_empty,by simp⟩
    | @insert k K _ _ ih =>
      obtain ⟨H,hH,inc,r,hr,hle,C,hc,bad⟩ := ih
        (fun r h j hj => no r h j (mem_insert_of_mem k hj))
      have miss : ¬Centered p b (insert (r,E k) F) :=
        fun h => no r hr k (mem_insert _ _) (hmax _ h)
      obtain ⟨H',hH',inc',r',hr',hle',C',hc',bad'⟩ := obstruction hf r (E k) (down k) miss
      refine ⟨H ∪ H',hH.union hH',union_subset inc inc',r',hr'.trans hr,?_,
        C ∪ C',hc.union hc',?_⟩
      · intro z hz
        exact hz.elim (fun h => hr'.trans (hle _ h)) (hle' _)
      intro l hl s hs u good j hj
      rcases hj with rfl|h
      · exact bad' l (fun h => hl (Or.inr h)) s hs u (fun z hz => good z (Or.inr hz))
      · exact bad l (fun h => hl (Or.inl h)) s (hs.trans hr') u
          (fun z hz => good z (Or.inl hz)) j h
  obtain ⟨H,hH,inc,r,hr,hle,C,hc,bad⟩ := block
  obtain ⟨l,hl,s,hs,u,good⟩ := hf H hH inc r (hr.trans hq) hle (C ∪ B) (hc.union hb)
  obtain ⟨t,ht,k,hk',ok⟩ := cover l (fun h => hl (Or.inr h)) s (hs.trans hr) u
  exact bad l (fun h => hl (Or.inl h)) t (ht.trans hs) (ht.trans u)
    (fun z hz v hv => good z hz v (hv.trans ht)) k hk' ok

end Moore.Fiber
