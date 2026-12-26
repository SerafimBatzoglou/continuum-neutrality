import Moore.NoCH
import Moore.Reading

/-!
The semantic assertions and exact continuum consequence. The tuple lookup
functions are fixed globally. The theorem works for every such lookup.
-/
namespace Moore
open Cardinal Ordinal Branches Set

def GoodLadder (C : Reading.LadderTable) : Prop :=
  ∀ δ < ω₁, Order.IsSuccLimit δ → Reading.LadderAt C δ

theorem ladder_exists : ∃ C, GoodLadder C := by
  classical
  have step (δ : Ordinal.{0}) : ∃ f : ℕ → Ordinal.{0}, δ < ω₁ → Order.IsSuccLimit δ →
      StrictMono f ∧ (∀ k, f k < δ) ∧ ∀ γ < δ, ∃ n, γ ≤ f n := by
    by_cases h : δ < ω₁ ∧ Order.IsSuccLimit δ
    · have hc := Cardinal.countable_Iio_of_lt_omega_one h.1
      obtain ⟨u,hu⟩ := hc.exists_eq_range ⟨0,h.2.pos⟩
      have hl (n : ℕ) : u n < δ := by
        show u n ∈ Iio δ
        rw [hu]
        exact mem_range_self n
      let f := Nat.rec (motive := fun _ => Ordinal.{0}) (u 0)
        (fun n x => max (Order.succ x) (u (n+1)))
      have hs (n : ℕ) : f (n+1) = max (Order.succ (f n)) (u (n+1)) := rfl
      refine ⟨f,fun _ _ => ⟨strictMono_nat_of_lt_succ (fun n =>
        (Order.lt_succ _).trans_le ((le_max_left _ _).trans_eq (hs n).symm)),?_,?_⟩⟩
      · intro k
        induction k with
        | zero => exact hl 0
        | succ k ih => rw [hs]; exact max_lt (h.2.succ_lt ih) (hl _)
      · intro γ hg
        have mem : γ ∈ range u := hu ▸ (show γ ∈ Iio δ from hg)
        obtain ⟨n,rfl⟩ := mem
        refine ⟨n,?_⟩
        cases n with
        | zero => exact le_rfl
        | succ n => rw [hs]; exact le_max_right _ _
    · exact ⟨fun _ => 0, fun hd hlim => False.elim (h ⟨hd,hlim⟩)⟩
  choose C hC using step
  exact ⟨C,hC⟩

/-- A tree relation determines the entire height map. -/
theorem tree_eq {X : Type} {T U : Tree X} (eq : T.rel = U.rel) : T = U := by
  have aux (S V : Tree X) (he : S.rel = V.rel) (x : X) : S.ht x ≤ V.ht x := by
    suffices ∀ i : Level, ∀ y, S.ht y = i → S.ht y ≤ V.ht y from this _ x rfl
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro y hy
      by_contra! lt
      obtain ⟨w,hw,hh⟩ := S.pred y _ lt.le
      have hi := ih _ (lt.trans_eq hy) w hh
      rw [hh] at hi
      rw [he] at hw
      have we := V.unique hw (V.refl y) (le_antisymm (V.mono hw) hi)
      subst w
      exact lt.ne hh.symm
  have he : T.ht = U.ht := funext fun x => le_antisymm (aux T U eq x) (aux U T eq.symm x)
  cases T
  cases U
  congr

abbrev Key := Set Level

/-- Indices of the four relations stored in a key. -/
structure Indexing where
  domain : Level → Level
  order : Level → Level → Level
  stored : Level → ℕ → Bool → Level → Level
  edge : Level → ℕ → Bool → Level → Level → Level

namespace Indexing
variable (E : Indexing) (A : Key)

def vertices : Set Level := {s | E.domain s ∈ A}
def agrees (T : Tree (E.vertices A)) : Prop :=
  ∀ x y, T.rel x y ↔ x = y ∨ E.order x.val y.val ∈ A

def Paths : Set (Set Level) :=
  {p | ∃ T : Tree (E.vertices A), E.agrees A T ∧
     ∃ B : Branch T, p = range (fun i => (B.node i).val)}

theorem few_paths (h : Phi) : #(E.Paths A) ≤ ℵ₁ := by
  classical
  by_cases e : ∃ T, E.agrees A T
  · obtain ⟨T,ht⟩ := e
    let f (B : Branch T) := range (fun i => (B.node i).val)
    have hs : E.Paths A ⊆ range f := by
      rintro p ⟨U,hu,B,rfl⟩
      have eq : U = T := tree_eq (funext fun x => funext fun y =>
        propext ((hu x y).trans (ht x y).symm))
      subst U
      exact mem_range_self B
    exact (Cardinal.mk_le_mk_of_subset hs).trans
      (Cardinal.mk_range_le.trans (branch_bound (h _ T)))
  · have em : E.Paths A = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro p ⟨T,ht,_⟩
      exact e ⟨T,ht⟩
    rw [em]
    simp

/-- Domain and order are the unions along the path. -/
def domainAlong (p : Set Level) (n : ℕ) (d : Bool) : Set Level :=
  {v | ∃ s ∈ p, E.stored s n d v ∈ A}

def side (p : Set Level) (n : ℕ) (d : Bool) (T : Tree (E.domainAlong A p n d)) : Prop :=
  ∀ x y, T.rel x y ↔ x = y ∨ ∃ s ∈ p, E.edge s n d x.val y.val ∈ A

def writes (p : E.Paths A) (r : Word) : Prop :=
  ∀ n, (∃ T, E.side A p.val n (r n) T ∧ Nonempty (Branch T)) ∧
       (∃ U, E.side A p.val n (!(r n)) U ∧ Special U)

theorem one_word {p : E.Paths A} {r s : Word}
    (hr : E.writes A p r) (hs : E.writes A p s) : r = s := by
  funext n
  by_contra hn
  have bit : (!(s n)) = r n := by cases h : s n <;> cases k : r n <;> simp_all
  obtain ⟨T,ht,⟨B⟩⟩ := (hr n).1
  have hsp := (hs n).2
  rw [bit] at hsp
  obtain ⟨U,hu,hU⟩ := hsp
  have eq : U = T := tree_eq (funext fun x => funext fun y =>
    propext ((hu x y).trans (ht x y).symm))
  subst U
  exact no_branch_of_special hU B

end Indexing

/-- All address components are genuine ordinals below the second uncountable ordinal. -/
def AtAddress (C : Reading.LadderTable) (i : Address) (A : Key) : Prop :=
  let a := i.1.toOrd.val
  let b := i.2.1.toOrd.val
  let c := i.2.2.toOrd.val
  ω₁ < a ∧ a < b ∧ b < c ∧ ∃ hc : ω₁ < c, Reading.PrefixReads C a b c hc A

theorem address_unique {C : Reading.LadderTable} {i : Address} {A B : Key}
    (ha : AtAddress C i A) (hb : AtAddress C i B) : A = B := by
  obtain ⟨_,_,_,_,ra⟩ := ha
  obtain ⟨_,_,_,_,rb⟩ := hb
  exact Reading.prefix_unique ra rb

/-- Semantic coding requirement. The input C is universally quantified. -/
def Psi (E : Indexing) : Prop :=
  ∀ C, GoodLadder C → ∀ r : Word, ∃ i A, AtAddress C i A ∧ ∃ p, E.writes A p r

theorem upper {E : Indexing} (h : Phi) (k : Psi E) : 𝔠 ≤ ℵ_ (2 : Ordinal.{0}) := by
  obtain ⟨C,hC⟩ := ladder_exists
  exact count_output (Path := fun A => ↥(E.Paths A)) (AtAddress C) E.writes
    (fun h₁ h₂ => address_unique h₁ h₂) (fun A => E.few_paths A h)
    (fun h₁ h₂ => E.one_word _ h₁ h₂) (k C hC)

theorem exact_continuum {E : Indexing} (h : Phi) (k : Psi E) :
    Cardinal.continuum.{0} = ℵ_ 2 := le_antisymm (upper h k) h.lower

end Moore
