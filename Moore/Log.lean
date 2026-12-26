import Moore.IterationSchedule
import Moore.Visits

/-!
Ground catalogues and the interpretation of bounded names. The real and
ladder catalogues can be chosen as soon as the corresponding prefix is
built. The final argument works for *any* such local enumerations.
-/
namespace Moore.Iteration
noncomputable section
open Cardinal Ordinal Set Moore.Reading
open Continuum (Index Value)
open Moore.Traces

variable {P S K : Type}

/-- Only the old names and the positive decision relations are stored.
In particular nothing asserts that all new sets in an extension already
occur in a ground set of names. -/
structure Log (P S K : Type) where
  real : S → K → ℕ → P → Prop
  entry : S → K → Addresses → P → Prop
  live : S → K → Prop
  words : Set (ℕ → P → Prop)
  tables : Set (Addresses → P → Prop)
  hit : ∀ r ∈ words, ∀ t ∈ tables, ∃ s k l,
    live s l ∧ r = real s k ∧ t = entry s l

section Ground
variable [Preorder P] {θ τ : Cardinal.{0}}

structure Books (P K : Type) [Preorder P] where
  book : K → ℕ → Value P
  catalog : K → Table P
  onto : Function.Surjective book
  full : Function.Surjective catalog

theorem choose_books (lt : ℵ₁ < θ) (le : θ ≤ τ)
    (pow : ∀ ρ < θ, τ ^ ρ ≤ τ) (size : #P ≤ τ)
    (cc : Continuum.ChainCondition θ P) : Nonempty (Books P (Index τ)) := by
  have inf := aleph0_lt_aleph_one.trans lt
  have h (I : Type) (hi : #I ≤ ℵ₁) :
      ∃ g : Index τ → I → Value P, Function.Surjective g := by
    have b := names_bound (inf.le.trans le) le pow size cc (hi.trans_lt lt)
    obtain ⟨e⟩ := (le_def _ _).mp (b.trans (mk_ord_toType _).ge)
    exact ⟨Function.invFun e,(Function.leftInverse_invFun e.injective).surjective⟩
  obtain ⟨f,hf⟩ := h ℕ (mk_nat.trans_le aleph0_lt_aleph_one.le)
  obtain ⟨g,hg⟩ := h Addresses table_size
  exact ⟨f,g,hf,hg⟩

def decisions {I : Type} (x : I → Value P) : I → P → Prop := fun i => (x i).atCond

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {F : Language A L W B}
  {T : Presentation F θ.ord} {R : ∀ i : Index θ, Presentation F i.toOrd.val}

theorem locate (reg : θ.IsRegular) (lt : ℵ₁ < θ) (cc : CC F θ.ord θ)
    (π : ∀ i, Restriction T (R i)) (b : ∀ i, Books (Cond F (R i)) K)
    (r : ℕ → Value (Cond F T)) (t : Table (Cond F T)) (ht : Ladder t) :
    ∃ a < θ.ord, ∀ j : Index θ, a ≤ j.toOrd.val → ∃ k l,
      Ladder ((b j).catalog l) ∧
      decisions r = (fun n p => ((b j).book k n).atCond ((π j).map.proj p)) ∧
      decisions t = (fun d p => ((b j).catalog l d).atCond ((π j).map.proj p)) := by
  have inf := aleph0_lt_aleph_one.trans lt
  obtain ⟨u,hu,hr⟩ := name_local reg inf cc (mk_nat.trans_lt inf) r
  obtain ⟨v,hv,hv'⟩ := name_local reg inf cc (table_size.trans_lt lt) t
  refine ⟨max u v,max_lt hu hv,?_⟩
  intro j h
  obtain ⟨hu',hv''⟩ := max_le_iff.mp h
  obtain ⟨x,hx⟩ := hr _ hu' j.toOrd.property.le _ (π j)
  obtain ⟨y,hy⟩ := hv' _ hv'' j.toOrd.property.le _ (π j)
  obtain ⟨k,rfl⟩ := (b j).onto x
  obtain ⟨l,rfl⟩ := (b j).full y
  exact ⟨k,l,reflect_ladder (π j) j.toOrd.property.le ht hy,
    funext fun n => funext fun p => propext (hx n p),
    funext fun d => funext fun p => propext (hy d p)⟩

def assemble (reg : θ.IsRegular) (lt : ℵ₁ < θ) (cc : CC F θ.ord θ)
    (π : ∀ i, Restriction T (R i)) (b : ∀ i, Books (Cond F (R i)) K) :
    Log (Cond F T) (Index θ) K where
  real j k n p := ((b j).book k n).atCond ((π j).map.proj p)
  entry j l d p := ((b j).catalog l d).atCond ((π j).map.proj p)
  live j l := Ladder ((b j).catalog l)
  words := range decisions
  tables := decisions '' {t | Ladder t}
  hit := by
    rintro _ ⟨r,rfl⟩ _ ⟨t,ht,rfl⟩
    obtain ⟨a,ha,h⟩ := locate reg lt cc π b r t ht
    let j : Index θ := ToType.mk ⟨a,ha⟩
    exact ⟨j,h j (by simp [j,ToType.toOrd])⟩
end Ground

namespace Log
variable (D : Log P S K) (G : Set P)

/-- Branch bits of the schedule are evaluated in the projected filter. -/
def WordMatches (r : Word) (d : ℕ → P → Prop) : Prop :=
  ∀ n, r n = true ↔ ∃ p ∈ G, d n p

def TableMatches (C : LadderTable) (d : Addresses → P → Prop) : Prop :=
  ∀ δ : Mu, Order.IsSuccLimit δ.toOrd.val → ∀ n ξ,
    C δ.toOrd.val n = ξ.toOrd.val ↔ ∃ p ∈ G, d (δ,n,ξ) p

theorem word_unique {r s : Word} {d : ℕ → P → Prop}
    (a : WordMatches G r d) (b : WordMatches G s d) : r = s :=
  funext fun n => by simpa using (a n).trans (b n).symm

theorem table_unique {C E : LadderTable} {d : Addresses → P → Prop}
    (good : GoodLadder C) (a : TableMatches G C d) (b : TableMatches G E d) :
    SameLadders E C := by
  intro δ lt lim
  have ord : (ℵ₁ : Cardinal.{0}).ord = ω₁ := ord_aleph 1
  let i : Mu := ToType.mk ⟨δ,lt.trans_eq ord.symm⟩
  have eq : i.toOrd.val = δ := by simp [i,ToType.toOrd]
  have hl : Order.IsSuccLimit i.toOrd.val := eq.symm ▸ lim
  funext n
  let x : Mu := ToType.mk ⟨C δ n,((good δ lt lim).2.1 n).trans (lt.trans_eq ord.symm)⟩
  have hx : x.toOrd.val = C δ n := by simp [x,ToType.toOrd]
  have val := (b i hl n x).mpr ((a i hl n x).mp (by rw [eq,hx]))
  rwa [eq,hx] at val

structure Coverage : Prop where
  real : ∀ r, ∃ d ∈ D.words, WordMatches G r d
  ladder : ∀ C, GoodLadder C → ∃ d ∈ D.tables, TableMatches G C d

variable {T : Template}
def Matches (rows : S → Run.Row T K) : Prop :=
  (∀ s k, WordMatches G ((rows s).plan.schedule k) (D.real s k)) ∧
  ∀ s l, D.live s l → ∃ j : (rows s).J,
    TableMatches G (@Successor.Stage.label _ _ _ (rows s).order (rows s).bottom
      _ _ _ _ _ (rows s).stage j) (D.entry s l)

theorem literal (cover : Coverage D G) (rows : S → Run.Row T K)
    (matchRows : Matches D G rows) : Syntax.Holds Syntax.psi := by
  apply Syntax.psi_iff.mpr
  intro C hc r
  obtain ⟨x,hx,rx⟩ := cover.real r
  obtain ⟨d,hd,ld⟩ := cover.ladder C hc
  obtain ⟨s,k,l,h,rfl,rfl⟩ := D.hit x hx d hd
  obtain ⟨j,matchTable⟩ := matchRows.2 s l h
  obtain ⟨i,address⟩ := Run.address T C ((rows s).seen j (table_unique G hc ld matchTable))
  exact ⟨i,T.key,address,Run.records T r
    (by rw [word_unique G rx (matchRows.1 s k)]; exact (rows s).writes k)⟩

end Log
end
end Moore.Iteration
