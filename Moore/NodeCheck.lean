import Moore.ScanCheck

/-!
# Node certificates

For any countable node, one rank function serves all four projections.
Exact lengths and exact ranks are checked by the bounded graph conditions
below. Conversely those conditions already imply countability.
-/
namespace Moore.Reading.Check

open Set Ordinal Cardinal
open scoped Classical
noncomputable section

abbrev O := Ordinal.{0}
variable {a b c k : O} {X Y : Set c.ToType}

structure Chart (c : O) where
  rank : c.ToType → I
  mu : I
  first : I
  second : I
  last : I

/-- The rank function restricted to the given cut is an order isomorphism
onto the displayed countable ordinal. -/
def Slice (Y : Set c.ToType) (k : O) (r : c.ToType → I) (d : I) : Prop :=
  (∀ x ∈ proj Y k, r x < d) ∧
  (∀ x ∈ proj Y k, ∀ y ∈ proj Y k, x < y ↔ r x < r y) ∧
  ∀ i : I, i < d → ∃ x ∈ proj Y k, r x = i

structure Correct (a b : O) (Y : Set c.ToType) (Z : Chart c) : Prop where
  mu : Slice Y ω₁ Z.rank Z.mu
  first : Slice Y a Z.rank Z.first
  second : Slice Y b Z.rank Z.second
  last : Slice Y c Z.rank Z.last
  init : ∀ x : c.ToType, x.toOrd.val < ω₁ → (x ∈ Y ↔ x.toOrd.val < Z.mu.toOrd.val)

variable {r : c.ToType → I} {d : I} {Z : Chart c}

theorem Slice.length (h : Slice Y k r d) : otp Y k = d.toOrd.val := by
  refine Eq.trans ?_ (type_toType d.toOrd.val)
  apply type_eq.mpr
  let f : proj Y k → d.toOrd.val.ToType := fun x =>
    ToType.mk ⟨(r x.val).toOrd.val,ToType.mk.symm.strictMono (h.1 _ x.property)⟩
  have inc : StrictMono f := fun x y hxy =>
    ToType.mk.strictMono (ToType.mk.symm.strictMono
      ((h.2.1 _ x.property _ y.property).mp hxy))
  have surj : Function.Surjective f := by
    intro y
    let i : I := ToType.mk ⟨y.toOrd.val,show y.toOrd.val < ω₁ from lt_trans y.toOrd.property d.toOrd.property⟩
    have hv : i.toOrd.val = y.toOrd.val := by simp [i,ToType.toOrd]
    have hi : i < d := ToType.mk.symm.lt_iff_lt.mp (hv.trans_lt y.toOrd.property)
    obtain ⟨x,hx,hxi⟩ := h.2.2 _ hi
    refine ⟨⟨x,hx⟩,?_⟩
    apply ToType.mk.symm.injective
    exact Subtype.ext (by simpa [f,hxi,ToType.toOrd] using hv)
  exact ⟨⟨Equiv.ofBijective f ⟨inc.injective,surj⟩,inc.lt_iff_lt⟩⟩

theorem Slice.rank (h : Slice Y k r d) {x : c.ToType} (hx : x ∈ proj Y k) :
    otp Y x.toOrd.val = (r x).toOrd.val := by
  apply Slice.length (r := r)
  have incl : proj Y x.toOrd.val ⊆ proj Y k := fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
  refine ⟨?_,fun _ hy _ hz => h.2.1 _ (incl hy) _ (incl hz),?_⟩
  · intro y hy
    exact (h.2.1 _ (incl hy) _ hx).mp (ToType.mk.symm.lt_iff_lt.mp hy.2)
  intro i hi
  obtain ⟨y,hy,he⟩ := h.2.2 i (hi.trans (h.1 _ hx))
  exact ⟨y,⟨hy.1,ToType.mk.symm.strictMono ((h.2.1 _ hy _ hx).mpr (he.trans_lt hi))⟩,he⟩

theorem Correct.count (h : Correct a b Y Z) : Y.Countable := by
  have hi : InjOn Z.rank Y := by
    intro x hx y hy he
    have ix : x ∈ proj Y c := ⟨hx,x.toOrd.property⟩
    have iy : y ∈ proj Y c := ⟨hy,y.toOrd.property⟩
    exact le_antisymm (le_of_not_gt fun hlt => ((h.last.2.1 y iy x ix).mp hlt).ne he.symm)
      (le_of_not_gt fun hlt => ((h.last.2.1 x ix y iy).mp hlt).ne he)
  apply countable_of_injective_of_countable_image hi
  apply (Branches.initial_countable Z.last).mono
  rintro _ ⟨x,hx,rfl⟩
  exact h.last.1 x ⟨hx,x.toOrd.property⟩

theorem Correct.initial (h : Correct a b Y Z) : InitialMu Y := by
  unfold InitialMu
  rw [h.mu.length]
  exact ⟨Z.mu.toOrd.property,h.init⟩

theorem otp_countable (h : Y.Countable) (k : O) : otp Y k < ω₁ := by
  rw [← ord_aleph,lt_ord,lt_aleph_one_iff,otp,card_type]
  exact mk_le_aleph0_iff.mpr ((h.mono (fun _ hx => hx.1 : proj Y k ⊆ Y)).to_subtype)

def index (p : O) : I :=
  if h : p < ω₁ then ToType.mk ⟨p,h⟩ else ToType.mk ⟨0,omega_pos 1⟩

theorem index_val {p : O} (h : p < ω₁) : (index p).toOrd.val = p := by
  simp [index,h,ToType.toOrd]

def chart (a b : O) (Y : Set c.ToType) : Chart c where
  rank x := index (otp Y x.toOrd.val)
  mu := index (otp Y ω₁)
  first := index (otp Y a)
  second := index (otp Y b)
  last := index (otp Y c)

theorem natural_slice (h : Y.Countable) (k : O) :
    Slice Y k (fun x => index (otp Y x.toOrd.val)) (index (otp Y k)) := by
  have eq (x : proj Y k) : (index (otp Y x.val.toOrd.val)).toOrd.val = typein LT.lt x :=
    (index_val (otp_countable h _)).trans (Game.rank_eq x).symm
  have len := index_val (otp_countable h k)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply ToType.mk.symm.lt_iff_lt.mp
    exact (index_val (otp_countable h _)).trans_lt ((rank_lt hx).trans_eq len.symm)
  · intro x hx y hy
    have he := typein_lt_typein LT.lt (a := (⟨x,hx⟩ : proj Y k)) (b := ⟨y,hy⟩)
    rw [← eq,← eq] at he
    exact he.symm.trans ToType.mk.symm.lt_iff_lt
  · intro i hi
    have lt : i.toOrd.val < otp Y k := lt_of_lt_of_eq (ToType.mk.symm.strictMono hi) len
    obtain ⟨x,hx⟩ := typein_surj (α := ↥(proj Y k)) LT.lt lt
    refine ⟨x.val,x.property,?_⟩
    apply ToType.mk.symm.injective
    exact Subtype.ext ((eq x).trans hx)

theorem chart_ok (a b : O) (h : Y.Countable) (hμ : InitialMu Y) :
    Correct a b Y (chart a b Y) :=
  ⟨natural_slice h _,natural_slice h _,natural_slice h _,natural_slice h _,
    fun x hx => (hμ.2 x hx).trans (by simp [chart,index_val (otp_countable h ω₁)])⟩

/-- Membership in a post-cutoff height image expressed without taking an
order type and without a minimization operator. -/
def Attained (P : Table) (X : Set c.ToType) (k : O) (r : c.ToType → I)
    (d : I) (n : ℕ) : Set ℕ :=
  {m | n ≤ m ∧ ∃ x ∈ proj X k, Height P d (r x) m}

theorem attained_eq {C : LadderTable} (sub : X ⊆ Y) (h : Slice Y k r d) (n : ℕ) :
    Attained (table C) X k r d n = imageHeights C X Y k n := by
  ext m
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [height_iff,h.length,h.rank (x := x) ⟨sub hx.1,hx.2⟩]

end
end Moore.Reading.Check
