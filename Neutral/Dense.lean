import Neutral.Lists
/-! The single-step list forcing. Words outside a condition's height
are ignored, so the presentation uses a preorder. -/
namespace Neutral.ListStep
open Moore Moore.Reading Set
open scoped Classical
noncomputable section

theorem finite_meet {δ γ : I} (L : Ladder δ) (K : Ladder γ) (ne : δ ≠ γ) :
    (range L.seq ∩ range K.seq).Finite := by
  rcases ne.lt_or_gt with h|h
  · exact (K.sparse.2 δ h).subset fun _ m =>
      ⟨m.2,(mem_Iio.mp (L.sparse.1 m.1)).le⟩
  · exact (L.sparse.2 γ h).subset fun _ m =>
      ⟨m.1,(mem_Iio.mp (K.sparse.1 m.2)).le⟩

theorem disjoint_tails {J : Type} [Countable J] {d : J → I} (inj : Function.Injective d)
    (L : ∀ i, Ladder (d i)) (η : I) (lt : ∀ i, η < d i) :
    ∃ cutoff : J → ℕ, (∀ i n, cutoff i ≤ n → η < (L i).seq n) ∧
      ∀ i j n m, cutoff i ≤ n → cutoff j ≤ m → (L i).seq n = (L j).seq m → i = j := by
  obtain ⟨k,hk⟩ := Countable.exists_injective_nat J
  have step (i) : ∃ t, ∀ n ≥ t, η < (L i).seq n ∧
      ∀ j, k j < k i → (L i).seq n ∉ range (L j).seq := by
    let S := k ⁻¹' Iio (k i)
    have small : S.Finite := (finite_Iio _).preimage hk.injOn
    have few : (⋃ j ∈ S, range (L i).seq ∩ range (L j).seq).Finite :=
      small.biUnion (fun j h => finite_meet _ _ (inj.ne (fun ij => (show k j < k i from h).ne.symm (congrArg k ij))))
    obtain ⟨b,hb⟩ := (few.preimage (L i).inc.injective.injOn).bddAbove
    obtain ⟨m,hm⟩ := (L i).tail (lt i)
    refine ⟨max (b+1) m,fun n hn => ⟨hm n (max_le_iff.mp hn).2,?_⟩⟩
    intro j l e
    exact (Nat.not_le_of_gt (max_le_iff.mp hn).1)
      (hb (show n ∈ (L i).seq ⁻¹' _ from mem_biUnion (show j ∈ S from l) ⟨⟨n,rfl⟩,e⟩))
  choose t a using step
  refine ⟨t,fun i n h => (a i n h).1,?_⟩
  intro i j n m hn hm e
  rcases lt_trichotomy (k i) (k j) with h|h|h
  · exact ((a j m hm).2 i h ⟨n,e⟩).elim
  · exact hk h
  · exact ((a i n hn).2 j h ⟨m,e.symm⟩).elim

def Success {δ : I} (L : Ladder δ) (f : Writer) (x : Word) :=
  ∃ z, Writes (f ∘ L.seq) z ∧ ∃ j, x = column z j

theorem extend_many {J : Type} [Countable J] {d : J → I} (inj : Function.Injective d)
    (L : ∀ i, Ladder (d i)) (η : I) (lt : ∀ i, η < d i) (X : J → Word) (f : Writer) :
    ∃ g : Writer, (∀ i < η, g i = f i) ∧ ∀ i, Success (L i) g (X i) := by
  obtain ⟨c,above,unique⟩ := disjoint_tails inj L η lt
  let word (i : J) := listWord (fun _ => X i)
  let R (x : I) (p : J × ℕ) := c p.1 ≤ p.2 ∧ (L p.1).seq p.2 = x
  let g : Writer := fun x => if h : ∃ p, R x p then piece (word h.choose.1) h.choose.2 else f x
  have writes (i : J) (n : ℕ) (hn : c i ≤ n) : (g ∘ (L i).seq) n = piece (word i) n := by
    have h : ∃ p, R ((L i).seq n) p := ⟨(i,n),hn,rfl⟩
    obtain ⟨m,e⟩ := h.choose_spec
    have eq := unique _ _ _ _ m hn e
    have pair : h.choose = (i,n) := Prod.ext eq
      ((L i).inc.injective ((congrArg (fun a => (L a).seq h.choose.2) eq.symm).trans e))
    simp only [g,dite_eq_left h,pair,Function.comp_apply]
  refine ⟨g,?_,?_⟩
  · intro i hi
    have no : ¬∃ p, R i p := by
      rintro ⟨⟨j,n⟩,m,e⟩
      exact hi.not_ge ((above j n m).trans_eq e).le
    exact dite_eq_right_iff.mpr (fun u => (no u).elim)
  intro i
  refine ⟨word i,⟨⟨c i,?_⟩,?_⟩,0,(listWord_column (fun _ => X i) 0).symm⟩
  · intro n hn; rw [writes i n hn]; exact fun _ => rfl
  intro k
  refine ⟨max (c i) (k+1),fun n hn => ?_⟩
  rw [writes i n (max_le_iff.mp hn).1]
  exact (max_le_iff.mp hn).2

variable {C : LadderTable} {g : GoodLadder C} {X : Stream}

def Valid (g : GoodLadder C) (X : Stream) (η : I) (f : Writer) :=
  ∀ δ ≤ η, ∀ l : AtLimit δ, Success (points C g l) f (X δ)

structure Condition (g : GoodLadder C) (X : Stream) where
  top : I
  words : Writer
  valid : Valid g X top words

instance : Preorder (Condition g X) where
  le q p := p.top ≤ q.top ∧ ∀ i < p.top, q.words i = p.words i
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ a b := ⟨b.1.trans a.1, fun i h => (a.2 i (h.trans_le b.1)).trans (b.2 i h)⟩

theorem same_tail {δ : I} (L : Ladder δ) {f s : Writer} {x : Word}
    (h : Success L f x) (e : ∃ m, ∀ n ≥ m, s (L.seq n) = f (L.seq n)) : Success L s x := by
  obtain ⟨z,⟨⟨i,hi⟩,len⟩,j,hj⟩ := h
  obtain ⟨m,hm⟩ := e
  refine ⟨z,⟨⟨max i m,?_⟩,?_⟩,j,hj⟩
  · intro n hn
    rw [Function.comp_apply,hm n (max_le_iff.mp hn).2]
    exact hi n (max_le_iff.mp hn).1
  intro k
  obtain ⟨a,b⟩ := len k
  refine ⟨max a m,fun n hn => ?_⟩
  rw [Function.comp_apply,hm n (max_le_iff.mp hn).2]
  exact b n (max_le_iff.mp hn).1

theorem extend (p : Condition g X) (γ : I) (l : p.top ≤ γ) :
    ∃ q ≤ p, q.top = γ := by
  let J := {δ : I | p.top < δ ∧ δ ≤ γ ∧ AtLimit δ}
  have : Countable J := ((Branches.segment_countable γ).mono
    (show J ⊆ Iic γ from fun _ h => h.2.1)).to_subtype
  obtain ⟨s,hs,t⟩ := extend_many (J := J) (d := Subtype.val) Subtype.val_injective
    (fun i => points C g i.property.2.2) p.top (fun i => i.property.1) (fun i => X i.val) p.words
  have ok : Valid g X γ s := by
    intro δ hd h
    rcases le_or_gt δ p.top with b|b
    · exact same_tail _ (p.valid _ b h) ⟨0,fun n _ => hs _ (((points C g h).low n).trans_le b)⟩
    · exact t ⟨δ,b,hd,h⟩
  exact ⟨⟨γ,s,ok⟩,⟨l,hs⟩,rfl⟩

theorem finite_changes (p : Condition g X) {s : Writer} {F : Set I}
    (h : F.Finite) (e : ∀ i ∉ F, s i = p.words i) : Valid g X p.top s := by
  intro δ hd l
  let L := points C g l
  obtain ⟨m,b⟩ := (h.preimage L.inc.injective.injOn).bddAbove
  exact same_tail L (p.valid _ hd l) ⟨m+1,fun n hn => e _ (fun hi => Nat.not_le_of_gt hn (b hi))⟩

end
end Neutral.ListStep
