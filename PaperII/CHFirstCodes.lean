import PaperII.CHFirstNodes
/-! # Codes for the target restrictions

For each countable cut take the range of the graph, its Kuratowski
components and all smaller ordinals including the two possible marks.
Enumeration with repetition covers the finite cuts as well. Positive
powers of two separate the membership addresses from the odd mark bits.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Ordinal Set
open scoped Classical
noncomputable section

private def bit (i j : ℕ) := 2^i * (2*j+1)

private theorem twice (i j : ℕ) : bit (i+1) j = 2 * bit i j := by
  rw [bit,bit,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

private theorem bit_inj {i j k l : ℕ} (e : bit i j = bit k l) : i = k ∧ j = l := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => simp [bit] at e; exact ⟨rfl,e⟩
    | succ k =>
      rw [twice,bit,pow_zero,one_mul] at e
      omega
  | succ i ih =>
    cases k with
    | zero =>
      rw [twice,show bit 0 l = 2*l+1 by simp [bit]] at e
      omega
    | succ k =>
      rw [twice,twice] at e
      obtain ⟨p,q⟩ := ih (Nat.mul_left_cancel (by decide : 0 < 2) e)
      exact ⟨congrArg Nat.succ p,q⟩

def encode (g : Key) (δ : I) (e : ℕ → ALM.V) : Word := fun n =>
  decide ((∃ j, n = 2*j+1 ∧ ALM.graph g δ (e j)) ∨
    ∃ i j, n = bit (i+1) j ∧ e i ∈ e j)

theorem encode_mark (g : Key) (δ : I) (e : ℕ → ALM.V) (i : ℕ) :
    encode g δ e (2*i+1) = true ↔ ALM.graph g δ (e i) := by
  rw [encode,decide_eq_true_eq]
  constructor
  · rintro (⟨j,h,t⟩|⟨k,j,h,_⟩)
    · rwa [show i = j by omega]
    rw [twice] at h
    omega
  exact fun h => Or.inl ⟨i,rfl,h⟩

theorem encode_link (g : Key) (δ : I) (e : ℕ → ALM.V) (i j : ℕ) :
    ALM.link (encode g δ e) i j ↔ e i ∈ e j := by
  change encode g δ e (bit (i+1) j) = true ↔ _
  rw [encode,decide_eq_true_eq]
  constructor
  · rintro (⟨k,h,_⟩|⟨k,l,h,t⟩)
    · rw [twice] at h
      omega
    obtain ⟨u,v⟩ := bit_inj h
    rwa [Nat.succ.inj u,v]
  exact fun h => Or.inr ⟨i,j,rfl,h⟩

private def atoms (δ : I) : Set ALM.V := toZFSet '' Iio (δ.toOrd.val + 2)

private def components (g : Key) (i : I) : Set ALM.V :=
  {{i.toOrd.val.toZFSet},{i.toOrd.val.toZFSet,ALM.mark g i},
    ZFSet.pair i.toOrd.val.toZFSet (ALM.mark g i)}

private def carrier (g : Key) (δ : I) : Set ALM.V :=
  atoms δ ∪ ⋃ i ∈ Iio δ, components g i

private theorem below (d : I) : (1 : O) < d.toOrd.val + 2 := by
  have h : (2 : O) ≤ d.toOrd.val + 2 := le_add_self
  exact one_lt_two.trans_le h

private theorem atoms_mem (δ : I) {x : ALM.V} (hx : x ∈ atoms δ) {y : ALM.V} (hy : y ∈ x) :
    y ∈ atoms δ := by
  obtain ⟨o,ho,rfl⟩ := hx
  obtain ⟨p,hp,rfl⟩ := mem_toZFSet_iff.mp hy
  exact ⟨p,hp.trans ho,rfl⟩

private theorem trans (g : Key) (δ : I) {x : ALM.V} (hx : x ∈ carrier g δ)
    {y : ALM.V} (hy : y ∈ x) : y ∈ carrier g δ := by
  rcases hx with hx|hx
  · exact Or.inl (atoms_mem δ hx hy)
  obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp hx
  have hs : i.toOrd.val.toZFSet ∈ atoms δ :=
    ⟨_,(show i.toOrd.val < δ.toOrd.val from ToType.mk.symm.strictMono hi).trans_le le_self_add,rfl⟩
  have hm : ALM.mark g i ∈ atoms δ := by
    refine ⟨_,?_,rfl⟩
    split
    · exact below δ
    exact zero_lt_one.trans (below δ)
  simp only [components,Set.mem_insert_iff,Set.mem_singleton_iff] at k
  rcases k with rfl|rfl|rfl
  · exact Or.inl ((ZFSet.mem_singleton.mp hy).symm ▸ hs)
  · rcases ZFSet.mem_pair.mp hy with rfl|rfl
    · exact Or.inl hs
    exact Or.inl hm
  exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,by
    rcases ZFSet.mem_pair.mp hy with rfl|rfl <;> simp [components]⟩)

theorem code_exists (g : Key) (δ : I) : ∃ r, ALM.presents r g δ := by
  have h : (carrier g δ).Countable := by
    apply Set.Countable.union
    · exact (Cardinal.countable_Iio_of_lt_omega_one
        (show δ.toOrd.val + 2 < ω₁ by
          rw [← one_add_one_eq_two,← add_assoc]
          have lim := Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph (1 : O))
          rw [Cardinal.ord_aleph] at lim
          exact lim.succ_lt (lim.succ_lt δ.toOrd.property))).image _
    exact (Branches.initial_countable δ).biUnion (fun i _ => by simp [components])
  have ne : (carrier g δ).Nonempty :=
    ⟨toZFSet 1,Or.inl ⟨_,below δ,rfl⟩⟩
  obtain ⟨e,he⟩ := h.exists_eq_range ne
  refine ⟨encode g δ e,e,?_,?_⟩
  · intro j x
    simp only [encode_link]
    constructor
    · intro l
      obtain ⟨i,hi⟩ := (show x ∈ range e from he ▸
        trans g δ (show e j ∈ carrier g δ from he.symm ▸ mem_range_self j) l)
      exact ⟨i,hi.symm ▸ l,hi⟩
    rintro ⟨i,k,rfl⟩
    exact k
  intro x
  simp only [encode_mark]
  constructor
  · rintro h
    have m : x ∈ carrier g δ := by
      obtain ⟨i,hi,rfl⟩ := h
      exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,by simp [components]⟩)
    obtain ⟨i,hi⟩ := (show x ∈ range e from he ▸ m)
    exact ⟨i,hi.symm ▸ h,hi⟩
  rintro ⟨i,t,rfl⟩
  exact t

end
end PaperII.CHFirst
