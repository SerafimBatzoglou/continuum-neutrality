import Continuum.SmallPreservation

/-!
# Extracting the inaccessible cardinal from a common large cardinal

The measure on the single domain of small subsets of θ suffices.
Only fineness, complements, constants and small meets are used.
-/

namespace Moore.Common
open Cardinal Continuum Continuum.Large Set

variable {θ : Cardinal.{0}} (M : NormalFine θ θ Prop)

private theorem meet {I : Type} (small : #I < θ) (X : I → Domain θ θ → Prop) :
    M.U (fun s => ∀ i, X i s) ↔ ∀ i, M.U (X i) := by
  simpa only [iInf_Prop_eq] using (M.complete I small X).to_iff

private theorem exists_of_large {X : Domain θ θ → Prop} (h : M.U X) : ∃ s, X s := by
  by_contra! h'
  have e : X = fun _ => False := funext fun s => propext (iff_false_intro (h' s))
  rwa [e, M.constant] at h

private theorem fine (a : Domain θ θ) : M.U (fun s => a.val ⊆ s.val) := by
  simpa only [iSup_Prop_eq, show (⊤ : Prop) = True from rfl, exists_prop,
    and_true, eq_iff_iff, iff_true] using M.fine a

private theorem small_set (s : Domain θ θ) : ∃ i, i ∉ s.val := by
  by_contra! h
  have e : s.val = Set.univ := eq_univ_of_forall h
  exact (s.property.ne (by rw [e,mk_univ,mk_ord_toType]))

include M in
theorem le_cof (inf : ℵ₀ < θ) : θ ≤ θ.ord.cof := by
  by_contra! lt
  obtain ⟨J,co,e⟩ := Order.exists_cof_eq (Index θ)
  rw [Ordinal.cof_toType] at e
  let a (j : J) : Domain θ θ := ⟨insert j.val (Iio j.val),
    mk_insert_le.trans_lt (add_lt_of_lt inf.le (Index.small _) (one_lt_aleph0.trans inf))⟩
  obtain ⟨s,hs⟩ := exists_of_large M ((meet M (e.trans_lt lt)
    (fun j s => (a j).val ⊆ s.val)).mpr (fun j => fine M (a j)))
  obtain ⟨i,hi⟩ := small_set s
  obtain ⟨j,hj,le⟩ := co i
  exact hi (hs ⟨j,hj⟩ (le.eq_or_lt.imp_right fun l => l))

private theorem and_large (inf : ℵ₀ < θ) {X Y : Domain θ θ → Prop}
    (h : M.U X) (k : M.U Y) : M.U (fun s => X s ∧ Y s) := by
  have sm : #Bool < θ := (mk_fintype _).trans_lt (natCast_lt_aleph0.trans inf)
  simpa using (meet M sm (fun b => if b then Y else X)).mpr (by
    intro b
    cases b
    · exact h
    · exact k)

include M in
theorem strongPrelimit (inf : ℵ₀ < θ) : θ.IsStrongPrelimit := by
  intro ρ lt
  by_contra! lo
  have card : #(Index θ) ≤ #(Set (Index ρ)) := by
    rw [mk_set,mk_ord_toType,mk_ord_toType]
    exact lo
  obtain ⟨f⟩ := card
  choose miss hmiss using (small_set (θ := θ))
  let bit (j : Index ρ) (s : Domain θ θ) : Prop := j ∈ f (miss s)
  let D (j : Index ρ) (s : Domain θ θ) : Prop := bit j s ↔ M.U (bit j)
  have decisions : M.U (fun s => ∀ j, D j s) := by
    apply (meet M ((mk_ord_toType ρ).trans_lt lt) D).mpr
    intro j
    by_cases h : M.U (bit j)
    · simp [D,h]
    · have e : D j = fun s => (bit j s)ᶜ := by
        funext s
        exact propext (by simp [D,h])
      rw [e,M.complement]
      exact h
  obtain ⟨s,hs⟩ := exists_of_large M decisions
  let a : Domain θ θ := ⟨{miss s},(mk_singleton _).trans_lt (one_lt_aleph0.trans inf)⟩
  obtain ⟨t,ht,contains⟩ := exists_of_large M (and_large M inf decisions (fine M a))
  have e : miss s = miss t := f.injective (Set.ext fun j => (hs j).trans (ht j).symm)
  exact hmiss t (e ▸ (show miss s ∈ t.val from contains (mem_singleton _)))

theorem inaccessible : Inamdar23 := by
  intro θ sc
  obtain ⟨M⟩ := sc.2 θ le_rfl
  exact ⟨sc.1,le_cof M sc.1,strongPrelimit M sc.1⟩

end Moore.Common
