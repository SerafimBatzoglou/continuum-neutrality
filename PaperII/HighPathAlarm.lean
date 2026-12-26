import PaperII.HighPathProf

/-!
# Quantitative alarm events for the entire array
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {p q : P}

open scoped ENNReal
variable {R S I : Type} [Preorder R] [Preorder S]
  {t : Traces P} {π : Projection R P}


open Forest Forest.Judge
variable {A : Family P X} {U : Book P X} {ε δ : ℝ}
  {r s : Cond P Y} {T : Input (Cond P Y)} {W : Listing (Cond P Y)} {x y z : Node}

open Neutral.Random (Entry numberNodes budget budget_pos)
variable {f : X → Node} {J : Finset I}

variable {L D E : Sheet} {B : Family P Sheet}

variable {a : ArrayOf P} {n m k : ℕ}

abbrev Earlier (x : Node) := {y : Node // numberNodes y < numberNodes x}

instance (x : Node) : Countable (Earlier x) :=
  ((segment_countable (numberNodes x)).preimage numberNodes.injective).mono
    (show {y | numberNodes y < numberNodes x} ⊆ _ from fun _ i => (show numberNodes _ < numberNodes x from i).le) |>.to_subtype

def chip (a : ArrayOf P) (x : Node) (n : ℕ) (G : Point P) : Chip :=
  (x,n,read (a x n) G)

theorem one_chip (a : ArrayOf P) (x : Node) (n : ℕ) (p : P) :
    ∃ q ≤ p, ∃ v, noted a q v ∧ ∀ᶠ G in generic q, chip a x n G = v := by
  obtain ⟨q,l,k,b⟩ := (a x n).total p
  exact ⟨q,l,(x,n,k),b,(read_at b).mono fun _ d => congrArg (fun y => (x,n,y)) d⟩

theorem chips (a : ArrayOf P) (n : ℕ) (s : Finset Node) (p : P) :
    ∃ q ≤ p, ∃ D : Sheet, (∀ v ∈ D, noted a q v) ∧ ∀ᶠ G in generic q, ∀ x ∈ s, chip a x n G ∈ D := by
  induction s using Finset.induction_on with
  | empty => exact ⟨p,le_rfl,∅,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨q,l,D,d,b⟩ := ih
    obtain ⟨r,i,v,k,g⟩ := one_chip a x n q
    refine ⟨r,i.trans l,insert v D,?_,?_⟩
    · intro u j
      rcases Finset.mem_insert.mp j with rfl|w
      · exact k
      exact Value.down _ i (d u w)
    filter_upwards [b.filter_mono (generic_mono i),g] with G y z
    intro u j
    rcases Finset.mem_insert.mp j with rfl|w
    · exact Finset.mem_insert.mpr (.inl z)
    exact Finset.mem_insert_of_mem (y _ w)

def clash (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) (x : Node) (n : ℕ) (y : Node) (G : Point P) :=
  charged t T W (chip a x n G) (chip a y n G) G

def alarm (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) (x : Node) (n : ℕ) (G : Point P) :=
  ⨆ y : Earlier x, clash t T W a x n y.val G

theorem tracked_clash (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) (x : Node) (n : ℕ) (y : Node) :
    Track (clash t T W a x n y) := by
  intro ε d p
  obtain ⟨q,k,v,_,b⟩ := one_chip a x n p
  obtain ⟨r,l,u,_,e⟩ := one_chip a y n q
  have h : Track (charged t T W v u) := by
    unfold charged
    split
    · exact (depicts t _).tracked.sup (depicts t _).tracked
    exact Track.const _
  obtain ⟨s,i,z,g⟩ := h ε d r
  refine ⟨s,i.trans (l.trans k),z,?_⟩
  filter_upwards [b.filter_mono (generic_mono (i.trans l)),
    e.filter_mono (generic_mono i),g] with G m n y
  rwa [clash,m,n]

theorem tracked_alarm (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) (x : Node) (n : ℕ) : Track (alarm t T W a x n) :=
  Track.iSup (F := fun y : Earlier x => clash t T W a x n y.val)
    (fun y => tracked_clash t T W a x n y.val)

theorem bounded_alarm (h : Safe t T W a) (x : Node) (n : ℕ) (p : P) :
    ∀ᶠ G in generic p, vol (alarm t T W a x n G) ≤ budget n := by
  have piece (s : Finset (Earlier x)) : ∀ᶠ G in generic p,
      vol (⨆ y : s, clash t T W a x n y.val.val G) ≤ budget n := by
    apply local_generic
    intro q _
    obtain ⟨r,l,D,i,u⟩ := chips a n (insert x (s.image Subtype.val)) q
    refine ⟨r,l,?_⟩
    filter_upwards [u,(h r D i).2] with G k b
    have z : (⨆ y : s, clash t T W a x n y.val.val G) ≤ load t T W D (chip a x n G) G :=
      iSup_le fun y => le_iSup (fun v : D => charged t T W (chip a x n G) v.val G)
        ⟨_,k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ y.property))⟩
    apply (vol_mono z).trans
    simpa [chip] using (b _ (k x (Finset.mem_insert_self ..))).le
  filter_upwards [eventually_countable_forall.mpr piece] with G y
  unfold alarm
  rw [vol_finite]
  exact ciSup_le y

def free (t : Traces P) (T : Input (Cond P Y)) (W : Listing (Cond P Y))
    (a : ArrayOf P) (x : Node) (n : ℕ) :=
  (truth (alarm t T W a x n))ᶜ

theorem available (h : Safe t T W a) (x : Node) (r : Cond P Y) :
    ∃ n, ∃ s ≤ r, (free t T W a x n).atCond s := by
  by_contra no
  have all (n) : ∀ᶠ G in generic r.stem, vol (eval r.event G) ≤ budget n := by
    have k : (truth (alarm t T W a x n)).atCond r := by
      apply Value.regular
      intro s l
      by_contra b
      exact no ⟨n,s,l,fun q j g => b ⟨q,j,g⟩⟩
    filter_upwards [((Track.depicts t (tracked_alarm t T W a x n)).at_iff r).mp k,
      bounded_alarm h x n r.stem] with G y d
    exact (vol_mono y).trans d
  obtain ⟨G,k,v⟩ := (r.pos.and (eventually_countable_forall.mpr all)).exists
  obtain ⟨n,u⟩ := exists_nat_one_div_lt (vol_pos.mpr k)
  exact u.not_ge (v n)

theorem avoid (w : Entries T W) (hx : Survives T W r x) (hy : Survives T W r y)
    (l : Rel T r x y ∨ Rel T r y x)
    (i : ((a x n).val k).atCond r.stem) (j : ((a y n).val k).atCond r.stem)
    (d : (free t T W a y n).atCond r) : ¬ numberNodes x < numberNodes y := by
  intro b
  apply d r le_rfl
  apply ((Track.depicts t (tracked_alarm t T W a y n)).at_iff r).mpr
  have h : ∀ᶠ G in generic r.stem, eval r.event G ≤
      val t (bond T W x y) G ⊔ val t (bond T W y x) G := by
    rcases l with o|o
    · exact (((depicts t _).at_iff r).mp ((bond_iff w).mpr ⟨hx,hy,o⟩)).mono
        fun _ z => z.trans le_sup_left
    exact (((depicts t _).at_iff r).mp ((bond_iff w).mpr ⟨hy,hx,o⟩)).mono
      fun _ z => z.trans le_sup_right
  filter_upwards [read_at i,read_at j,h] with G u v g
  apply le_trans _ (le_iSup (fun z : Earlier y => clash t T W a y n z.val G) ⟨x,b⟩)
  simpa only [clash,charged,chip,u,v,b,and_self,ite_true] using g

theorem solved (b : backed t T) : Forest.Solved T := by
  obtain ⟨W,w,a,h⟩ := b
  let chosen (r : Cond P Y) (x : Node) (n : ℕ) :=
    (free t T W a x n).atCond r ∧ ∀ m < n, ∀ s ≤ r, ¬(free t T W a x m).atCond s
  let L (r : Cond P Y) (x : Node) (c : ℕ) := ∃ n k, c = Nat.pair n k ∧
    chosen r x n ∧ ((a x n).val k).atCond r.stem
  refine ⟨W,L,w,?_⟩
  constructor
  · intro r x
    let j := available h x r
    let n := Nat.find j
    obtain ⟨s,l,m⟩ := Nat.find_spec j
    obtain ⟨q,k,i,e⟩ := (a x n).total s.stem
    have u := Cond.shift_le k
    exact ⟨s.shift k,u.trans l,_,n,i,rfl,⟨Value.down _ u m,fun y g v b i =>
      Nat.find_min j g ⟨v,b.trans (u.trans l),i⟩⟩,e⟩
  · rintro r s x c l ⟨n,k,rfl,⟨u,y⟩,j⟩
    exact ⟨n,k,rfl,⟨Value.down _ l u,fun m b v k => y m b v (k.trans l)⟩,Value.down _ l.1 j⟩
  · rintro r x _ _ ⟨n,k,rfl,⟨b,c⟩,i⟩ ⟨m,j,rfl,⟨e,d⟩,g⟩
    rcases lt_trichotomy n m with l|rfl|l
    · exact (d n l r le_rfl b).elim
    · rw [(a x n).single _ _ _ i g]
    exact (c m l r le_rfl e).elim
  rintro r x y _ i j l ⟨n,k,rfl,⟨u,_⟩,b⟩ ⟨m,d,e,⟨o,_⟩,c⟩
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp e
  exact numberNodes.injective (le_antisymm (le_of_not_gt (avoid w j i (.inr l) c b u))
    (le_of_not_gt (avoid w i j (.inl l) b c o)))

end Rain

end
end PaperII.HighPath
