import PaperII.CHSecondComplete
import Neutral.Widths

/-! # Deciding one filtration node over a totally proper prefix -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

def member (X : Data P) (i : I) {c : O} (x : c.ToType) := X 8 [lv i,grd c x]

def Fixed (X : Data P) (p : P) (i : I) {c : O} (S : Set c.ToType) :=
  ∀ x, Local p (member X i x) (x ∈ S)

theorem Fixed.down {S : Set c.ToType} (h : Fixed X p i S) (l : q ≤ p) : Fixed X q i S :=
  fun x => (h x).down l

theorem Fixed.unique {S U : Set c.ToType} (h : Fixed X p i S) (k : Fixed X p i U) :
    S = U := Set.ext fun x => ((h x) p le_rfl).symm.trans ((k x) p le_rfl)

def rank (X : Data P) (i : I) {c : O} (x : c.ToType) (k : I) :=
  X 9 [lv i,grd c x,lv k]

theorem rank_selected {x : c.ToType} (h : (filtration X a b c).atCond p)
    (v : (member X i x).atCond p) :
    ∃ q ≤ p, ∃ k, (rank X i x k).atCond q ∧ (member X i x).atCond q := by
  obtain ⟨q,l,k,u,_⟩ := (some_at ..).mp ((allO_at ..).mp (all_lv.mp h.1.1 i) x) p le_rfl
  exact ⟨q,l,k,u,Value.down _ l v⟩

theorem rank_below (h : (segment X c (lv i) c (lv j)).atCond p) {x : c.ToType} {k : I}
    (v : (member X i x).atCond p) (u : (rank X i x k).atCond p) :
    k < j :=
  (lv_ord ..).mp ((imp_at ..).mp (all_lv.mp
    ((imp_at ..).mp ((allO_at ..).mp h.1 x) p le_rfl ⟨v,x.toOrd.property⟩) k) p le_rfl u)

theorem rank_at (h : (segment X c (lv i) c (lv j)).atCond p) {k : I} (l : k < j) :
    ∃ q ≤ p, ∃ x : c.ToType, (member X i x ⊓ rank X i x k).atCond q := by
  obtain ⟨q,d,x,⟨v,_⟩,u⟩ := (some_at ..).mp ((imp_at ..).mp
    (all_lv.mp h.2.2 k) p le_rfl ((lv_ord ..).mpr l)) p le_rfl
  exact ⟨q,d,x,v,u⟩

theorem rank_unique (h : (segment X c (lv i) c (lv j)).atCond p) {x y : c.ToType}
    {k : I} (v : (member X i x ⊓ rank X i x k).atCond p)
    (u : (member X i y ⊓ rank X i y k).atCond p) : x = y := by
  have sep (z t : c.ToType) (m : (member X i z ⊓ rank X i z k).atCond p)
      (n : (member X i t ⊓ rank X i t k).atCond p) : ¬ z < t := by
    have a := (imp_at ..).mp ((allO_at ..).mp h.2.1 z) p le_rfl ⟨m.1,z.toOrd.property⟩
    have b := (imp_at ..).mp ((allO_at ..).mp a t) p le_rfl ⟨n.1,t.toOrd.property⟩
    have r := (imp_at ..).mp ((imp_at ..).mp (all_lv.mp (all_lv.mp b k) k) p le_rfl m.2)
      p le_rfl n.2
    exact fun l => (lt_irrefl (lv k)) ((imp_at ..).mp r.1 p le_rfl
      (Ordinal.ToType.mk.symm.strictMono l))
  exact le_antisymm (not_lt.mp (sep _ _ u v)) (not_lt.mp (sep _ _ v u))

theorem node (tot : Total P) (h : (filtration X a b c).atCond p) (i : I) :
    ∃ q ≤ p, ∃ S : Set c.ToType, S.Countable ∧ Fixed X q i S := by
  obtain ⟨t,y,d,l⟩ := (some_at ..).mp (all_lv.mp h.2.1 i) p le_rfl
  obtain ⟨t₁,y₁,_,l₁⟩ := (some_at ..).mp l t le_rfl
  obtain ⟨t₂,y₂,_,l₂⟩ := (some_at ..).mp l₁ t₁ le_rfl
  obtain ⟨r,y₃,j,l₃⟩ := (some_at ..).mp l₂ t₂ le_rfl
  have seg : (segment X c (lv i) c (lv j)).atCond r := l₃.2.2.2.2.2.2.2.1
  have rp := y₃.trans (y₂.trans (y₁.trans y))
  have : Countable (Iio j) := (Branches.initial_countable j).to_subtype
  let D (k : Iio j) := {u : P | ¬Compatible u r ∨
    ∃ x : c.ToType, (member X i x ⊓ rank X i x k.val).atCond u}
  have de (k) : Prefix.Dense (D k) := by
    intro z
    by_cases b : Compatible z r
    · obtain ⟨w,g,e⟩ := b
      obtain ⟨v,a,m⟩ := rank_at (Value.down _ e seg) k.property
      exact ⟨v,a.trans g,Or.inr m⟩
    exact ⟨z,le_rfl,Or.inl b⟩
  obtain ⟨q,b,g⟩ := together tot D de r
  have read (k : Iio j) : ∃ x : c.ToType, (member X i x ⊓ rank X i x k.val).atCond q := by
    obtain ⟨v,m,l⟩ := g k
    obtain ⟨x,o⟩ := m.resolve_left (not_not.mpr ⟨q,l,b⟩)
    exact ⟨x,Value.down _ l o⟩
  choose f e using read
  refine ⟨q,b.trans rp,range f,countable_range _,?_⟩
  intro x u l
  constructor
  · intro v
    obtain ⟨w,m,k,rk,cx⟩ := rank_selected (Value.down _ (l.trans (b.trans rp)) h) v
    have sw := Value.down _ (m.trans (l.trans b)) seg
    let a : Iio j := ⟨k,rank_below sw cx rk⟩
    exact ⟨a,rank_unique sw (Value.down _ (m.trans l) (e a)) ⟨cx,rk⟩⟩
  rintro ⟨k,rfl⟩
  exact Value.down _ l (e k).1

theorem mono (h : (filtration X a b c).atCond p) (k : i ≤ j) {x : c.ToType}
    (m : (member X i x).atCond p) : (member X j x).atCond p :=
  (imp_at ..).mp ((allO_at ..).mp ((imp_at ..).mp
    (all_lv.mp (all_lv.mp h.2.2.2.1 i) j) p le_rfl
      (fun _ _ l => k.not_gt ((lv_ord ..).mp l))) x) p le_rfl m

theorem cover (h : (filtration X a b c).atCond p) (x : c.ToType) :
    ∃ q ≤ p, ∃ i, (member X i x).atCond q :=
  (some_at ..).mp ((allO_at ..).mp h.2.2.2.2.1 x) p le_rfl

theorem continuous (h : (filtration X a b c).atCond p) (l : AtLimit i) {x : c.ToType}
    (m : (member X i x).atCond p) : ∃ q ≤ p, ∃ j < i, (member X j x).atCond q := by
  obtain ⟨q,d,j,a,u⟩ := (some_at ..).mp ((imp_at ..).mp ((allO_at ..).mp
    ((imp_at ..).mp (all_lv.mp h.2.2.2.2.2 i) p le_rfl
      ((Local.limit p i).of (Check.limit_iff.mpr l))) x) p le_rfl m) p le_rfl
  exact ⟨q,d,j,(lv_ord ..).mp a,u⟩

theorem height (h : (filtration X a b c).atCond p) {x : c.ToType}
    (m : (member X i x).atCond p) (k : x.toOrd.val = lv δ) :
    ∃ q ≤ p, ∃ j > δ, (X 10 [lv i,lv j]).atCond q := by
  obtain ⟨t,y,d,l⟩ := (some_at ..).mp (all_lv.mp h.2.1 i) p le_rfl
  obtain ⟨t₁,y₁,_,l₁⟩ := (some_at ..).mp l t le_rfl
  obtain ⟨t₂,y₂,_,l₂⟩ := (some_at ..).mp l₁ t₁ le_rfl
  obtain ⟨r,y₃,_,l₃⟩ := (some_at ..).mp l₂ t₂ le_rfl
  have rp := y₃.trans (y₂.trans (y₁.trans y))
  have e := (imp_at ..).mp ((allO_at ..).mp l₃.2.2.2.2.2.2.2.2 x)
    r le_rfl (k.trans_lt (lv_lt _))
  exact ⟨r,rp,d,(lv_ord ..).mp (k.symm.trans_lt
    (show x.toOrd.val < lv d from (imp_at ..).mp e.1 r le_rfl (Value.down _ rp m))),l₃.1⟩


end Filter

end
end PaperII.CHSecond
