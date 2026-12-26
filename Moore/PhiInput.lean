import Moore.PhiForcing

/-!
# The small forcing input as a no-weak-Kurepa statement

Here the external hypothesis no longer mentions lists. It says that
over a small ccc order a condition cannot force more than ℵ₁ pairwise
distinct paths through a named tree on ω₁ × ω₁. For each starting
condition take a maximal family of mutually forced distinct paths.
Normalize their decisions, then combine all the families into one list.
-/

namespace Moore.PhiTree

open Moore.Branches Moore.FS
open Set Cardinal
open Continuum (Value CCC Index)

variable {P : Type} [Preorder P] {T : Input P} {b : P} {D E : Decision P}

def Different (b : P) (D E : Decision P) :=
  ∀ p ≤ b, ∃ q ≤ p, ∃ x y, D q x ∧ E q y ∧ x.1 = y.1 ∧ x ≠ y

theorem Different.symm (h : Different b D E) : Different b E D := by
  intro p l
  obtain ⟨q,u,x,y,v,w,e,n⟩ := h p l
  exact ⟨q,u,y,x,w,v,e.symm,n.symm⟩

def NoSmallWeakKurepa :=
  ∀ (P : Type) [Preorder P], #P ≤ ℵ₁ → CCC P →
    ∀ T : Input P, TreeLaw T → ∀ b : P, ∀ F : Set (Decision P),
      (∀ D ∈ F, Path T b D) → F.Pairwise (Different b) → #F ≤ ℵ₁

def normalize (b : P) (D : Decision P) (p : P) (x : Node) :=
  p ≤ b ∧ ∀ q ≤ p, ∃ r ≤ q, D r x

theorem Path.normalize_entry (d : Path T b D) {p : P} (u : p ≤ b) :
    Path T p (normalize b D) where
  down _ l h := ⟨l.trans h.1,fun r v => h.2 r (v.trans l)⟩
  dense q l i := by
    obtain ⟨r,v,x,he,m⟩ := d.dense q (l.trans u) i
    have rb := v.trans (l.trans u)
    exact ⟨r,v,x,he,rb,fun s w => ⟨s,le_rfl,d.down rb w m⟩⟩
  live := by
    intro q x _ m
    apply (T (.inl x)).regular
    intro r l
    obtain ⟨s,v,hs⟩ := m.2 r l
    exact ⟨s,v,d.live (v.trans (l.trans m.1)) hs⟩
  chain := by
    intro q x y _ a c e
    apply (T (.inr (x,y))).regular
    intro r l
    obtain ⟨s,v,m⟩ := a.2 r l
    obtain ⟨t,w,n⟩ := c.2 s (v.trans l)
    have sb := v.trans (l.trans a.1)
    exact ⟨t,w.trans v,d.chain (w.trans sb) (d.down sb w m) n e⟩

theorem maximal_paths (T : Input P) (law : TreeLaw T) (b : P) :
    ∃ F : Set (Decision P), (∀ D ∈ F, Path T b D) ∧ F.Pairwise (Different b) ∧
      ∀ D, Path T b D → ∃ E ∈ F, ¬Different b D E := by
  let S := {F : Set (Decision P) | (∀ D ∈ F, Path T b D) ∧ F.Pairwise (Different b)}
  have upper : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ F ∈ S, ∀ G ∈ c, G ⊆ F := by
    intro c sub lin
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · intro D m
      obtain ⟨G,h,k⟩ := mem_sUnion.mp m
      exact (sub h).1 _ k
    · intro D m E n ne
      obtain ⟨G,h,k⟩ := mem_sUnion.mp m
      obtain ⟨H,u,v⟩ := mem_sUnion.mp n
      obtain ⟨U,w,j,l⟩ := lin.directedOn G h H u
      exact (sub w).2 (j k) (l v) ne
  obtain ⟨F,⟨path,diff⟩,maxi⟩ := zorn_subset S upper
  refine ⟨F,path,diff,?_⟩
  intro D h
  by_contra! no
  have ok : insert D F ∈ S := by
    constructor
    · rintro E (rfl|m)
      · exact h
      · exact path E m
    · exact pairwise_insert.mpr ⟨diff,fun E m _ => ⟨no E m,(no E m).symm⟩⟩
  have inF := maxi ok (subset_insert _ _) (mem_insert _ _)
  obtain ⟨q,l,x,y,u,v,e,n⟩ := no D inF b le_rfl
  -- A path has unique decisions at any fixed level whenever the input
  -- satisfies the tree laws.
  exact n (h.unique law l u v e)

theorem small_forcing_bound (small : NoSmallWeakKurepa) : SmallForcingBound := by
  classical
  intro P inst size cc T h
  choose F path diff full using maximal_paths T h
  let Z := Σ b, ↥(F b)
  have sz : #Z ≤ ℵ₁ := by
    rw [mk_sigma]
    apply (sum_le_mk_mul_iSup _).trans
    apply (mul_le_mul' size _).trans_eq (mul_eq_self aleph0_lt_aleph_one.le)
    exact ciSup_le' (fun b => small P size cc T h b (F b) (path b) (diff b))
  obtain ⟨a⟩ := (Cardinal.le_def _ _).mp (sz.trans level_card.ge)
  let mk (z : Z) := normalize z.1 z.2.val
  let L : Listing P := Function.extend a mk (fun _ _ _ => False)
  have eq (z : Z) : L (a z) = mk z := a.injective.extend_apply _ _ _
  refine ⟨L,?_,?_⟩
  · intro i p x m
    by_cases ex : ∃ z, a z = i
    · obtain ⟨z,rfl⟩ := ex
      rw [eq] at m ⊢
      exact (path _ _ z.2.property).normalize_entry m.1
    · unfold L at m
      rw [Function.extend_apply' _ _ _ ex] at m
      exact m.elim
  · intro b D d
    obtain ⟨E,m,agree⟩ := full b D d
    unfold Different at agree
    push Not at agree
    obtain ⟨p,l,he⟩ := agree
    let z : Z := ⟨b,E,m⟩
    refine ⟨p,l,a z,?_⟩
    intro q u x hx
    rw [eq]
    refine ⟨u.trans l,?_⟩
    intro r v
    obtain ⟨s,w,y,e,hy⟩ := (path b E m).dense r (v.trans (u.trans l)) x.1
    have same := he s (w.trans (v.trans u)) x y
      (d.down (u.trans l) (w.trans v) hx) hy e.symm
    exact ⟨s,w,same.symm ▸ hy⟩

theorem first_forcing {τ : Cardinal.{0}} (small : NoSmallWeakKurepa)
    (reg : τ.IsRegular) (lt : ℵ₁ < τ) (pow : τ ^ ℵ₁ = τ) :
    ∃ D : Plan (Index τ) Label, Result τ D :=
  construct (small_forcing_bound small) reg lt pow

/-- Restrict a Boolean name to the cone below b, taking the empty
tree outside. The first clause records agreement below b, even on
conditions incompatible with all positive membership decisions. -/
def masked (b : P) (T : Input P) : Input P :=
  fun l => Value.close fun p => p ≤ b ∧ (T l).atCond p

theorem masked_iff (T : Input P) (l : Field) {p : P} (m : p ≤ b) :
    (masked b T l).atCond p ↔ (T l).atCond p := by
  constructor
  · intro d
    apply (T l).regular
    intro q u
    obtain ⟨r,v,_,t⟩ := d q u
    exact ⟨r,v,t⟩
  · exact fun h q u => ⟨q,le_rfl,u.trans m,(T l).down u h⟩

structure TreeBelow (T : Input P) (b : P) : Prop where
  refl : ∀ {p x}, p ≤ b → Live T p x → Rel T p x x
  dom : ∀ {p x y}, p ≤ b → Rel T p x y → Live T p x ∧ Live T p y
  mono : ∀ {p x y}, p ≤ b → Rel T p x y → x.1 ≤ y.1
  trans : ∀ {p x y z}, p ≤ b → Rel T p x y → Rel T p y z → Rel T p x z
  unique : ∀ {p x y z}, p ≤ b → Rel T p x z → Rel T p y z → x.1 = y.1 → x = y
  pred : ∀ {p x}, p ≤ b → Live T p x → ∀ i ≤ x.1, ∃ q ≤ p, ∃ y, y.1 = i ∧ Rel T q y x

theorem TreeBelow.mask (h : TreeBelow T b) : TreeLaw (masked b T) where
  refl := by
    intro p x m q u
    obtain ⟨r,v,l,n⟩ := m q u
    exact ⟨r,v,l,h.refl l n⟩
  dom := by
    intro p x y m
    constructor
    · intro q u
      obtain ⟨r,v,l,n⟩ := m q u
      exact ⟨r,v,l,(h.dom l n).1⟩
    · intro q u
      obtain ⟨r,v,l,n⟩ := m q u
      exact ⟨r,v,l,(h.dom l n).2⟩
  mono := by
    intro p x y m
    obtain ⟨r,_,l,n⟩ := m p le_rfl
    exact h.mono l n
  trans := by
    intro p x y z m n q u
    obtain ⟨r,v,l,t⟩ := m q u
    obtain ⟨s,w,k,a⟩ := n r (v.trans u)
    exact ⟨s,w.trans v,k,h.trans k ((T _).down w t) a⟩
  unique := by
    intro p x y z m n e
    obtain ⟨r,v,_,t⟩ := m p le_rfl
    obtain ⟨s,w,k,a⟩ := n r v
    exact h.unique k ((T _).down w t) a e
  pred := by
    intro p x m i hi
    obtain ⟨r,v,l,t⟩ := m p le_rfl
    obtain ⟨s,w,y,e,a⟩ := h.pred l t i hi
    exact ⟨s,w.trans v,y,e,(masked_iff T _ (w.trans l)).mpr a⟩

theorem Result.below {τ : Cardinal.{0}} {D : Plan (Index τ) Label} (r : Result τ D)
    (p : Full D) (T : Input (Full D)) (h : TreeBelow T p) :
    ∃ U, TreeLaw U ∧ CertificateName U ∧
      ∀ l q, q ≤ p → ((U l).atCond q ↔ (T l).atCond q) :=
  ⟨_,h.mask,r.phi _ h.mask,fun l _ m => masked_iff T l m⟩

theorem has_top {I : Type} [LinearOrder I] (D : Plan I Label) :
    ∃ p : Full D, ∀ q, q ≤ p := ⟨FS.empty D univ,fun _ => empty_subset _⟩

end Moore.PhiTree
