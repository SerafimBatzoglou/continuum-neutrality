import PaperII.HighSecondSeries

/-! # Enriching a filtration node by the decided part of the key

The uniqueness proof uses only the word at that height and equality of
single bit decisions. It never compares two full completions of the key.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Moore.Reading Moore.Iteration.Ground
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}
variable [Preorder Y] [OrderTop Y] {i : O}

namespace Program
variable {P : Program θ κ Y}

open Page
open Continuum (Value)
variable {T : Presentation P.F θ.ord}

open Moore.PsiBool (lv lev lv_lev lv_ord lv_lt grd Sequence SoundMark ProperPair changeEntry)
open Ordinal

structure Release (T : Presentation P.F θ.ord) where
  key : PsiBool.Word (Cond _ T)
  decide : ∀ p : Cond _ T, ∀ δ < ω₁, Order.IsSuccLimit δ →
    ∃ q ≤ p, ∃ w K, P.reader.word (start q.plan).aux δ w ∧
      K ⊆ Iio (lev δ) ∧ (∃ f, Check.Presentation (lev δ) w K f) ∧
      ∀ j < lev δ, PsiBool.Local q (key (lv j)) (j ∈ K)

namespace Release
open Layout

structure Carrier (i : O) where
  val : Set Object
  property : Skolem.Node frame cut (Order.succ i) val
  word : Moore.Word
  key : Key
  small : key ⊆ Iio (lev (frame.height val))
  pres : ∃ f, Check.Presentation (lev (frame.height val)) word key f

abbrev ht (x : Carrier i) := lev (frame.height x.val)
theorem facts (i : O) : Coding.Data.Facts (data blankTable words) i
    {x | Skolem.Node frame cut (Order.succ i) x} :=
  Coding.Data.facts (aligned blankTable words _) correct (fun _ h => onLevel blankTable words h)

theorem height (x : Carrier i) : lv (ht x) = frame.height x.val :=
  lv_lev ((facts i).height _ x.property)

theorem lt_iff {x y : Carrier i} : ht x < ht y ↔ frame.height x.val < frame.height y.val := by
  rw [← lv_ord,height,height]

variable (D : Release T) {x y : Carrier i} {p q : Cond _ T}
local notation "J" => Order.succ i

def occurs (p : Cond _ T) (x : Carrier i) : Prop :=
  x.val ∈ frame.nodes p.plan.gens J ∧ P.reader.word (start p.plan).aux (frame.height x.val) x.word ∧
    ∀ j < ht x, PsiBool.Local p (D.key (lv j)) (j ∈ x.key)

theorem enrich (p : Cond _ T) {z : Set Object} (m : z ∈ frame.nodes p.plan.gens J)
    (hi : i < θ.ord) : ∃ q ≤ p, ∃ x : Carrier i, D.occurs q x ∧ x.val = z := by
  have shape : Skolem.Node frame cut J z := by
    obtain ⟨g,l,k,rfl⟩ := m
    exact (p.good.gen _ l).2.2.2.2 _ k
  obtain ⟨q,h,w,K,u,k,e,v⟩ :=
    D.decide p _ ((facts i).height z shape) ((facts i).limit z shape)
  exact ⟨q,h,⟨z,shape,w,K,k,e⟩,⟨(h _ (Order.succ_le_of_lt hi)).1 m,u,v⟩,rfl⟩

theorem occurs_down (hi : i < θ.ord) (l : q ≤ p) (h : D.occurs p x) : D.occurs q x :=
  ⟨(l J (Order.succ_le_of_lt hi)).1 h.1,P.reader.lower (read_mono l).1 h.2.1,
    fun j m => (h.2.2 j m).down l⟩

theorem single (a : D.occurs p x) (b : D.occurs p y) (e : x.val = y.val) : x = y := by
  obtain ⟨_,_,_,u⟩ := P.reader.sound (start p.plan).aux
  have w := ((u _ _ a.2.1).trans (congrArg _ (congrArg frame.height e))).trans (u _ _ b.2.1).symm
  have eq : ht x = ht y := congrArg (fun v => lev (frame.height v)) e
  have k : x.key = y.key := by
    ext j
    by_cases h : j < ht x
    · exact (a.2.2 j h).atP.symm.trans (b.2.2 j (h.trans_eq eq)).atP
    exact iff_of_false (fun m => h (x.small m)) (fun m => h (show j < ht x by
      rw [eq]; exact y.small m))
  cases x
  cases y
  congr

theorem compare (hi : i < θ.ord) (a : D.occurs p x) (b : D.occurs p y) :
    x = y ∨ frame.Below J x.val y.val ∨ frame.Below J y.val x.val :=
  (p.good.chain J (Order.succ_le_of_lt hi) a.1 b.1).imp_left (D.single a b)

theorem covers (hi : i < θ.ord) (p : Cond _ T) (z : (cuts i).c.ToType) :
    ∃ q ≤ p, ∃ x : Carrier i, D.occurs q x ∧ z ∈ point i x.val := by
  obtain ⟨q,l,x,m,a⟩ := visit (Order.succ_le_of_lt hi) (stamp_mem blankTable words z) p
  obtain ⟨r,k,y,h,e⟩ := D.enrich q m hi
  exact ⟨r,k.trans l,y,h,by rw [e]; exact a⟩

theorem stamp_iff (x : Carrier i) (j : Level) :
    embedCut (cuts i).hc j ∈ point i x.val ↔ j < ht x := by
  have eq : (embedCut (cuts i).hc j).toOrd.val = lv j := by
    simp [embedCut,lv,grd,Ordinal.ToType.toOrd]
  have h := (facts i).initial _ x.property
  refine (h.2.2 _ (eq.trans_lt (lv_lt _))).trans ?_
  rw [h.1]
  change (embedCut (cuts i).hc j).toOrd.val < frame.height x.val ↔ _
  rw [eq]
  rw [← height x]
  exact lv_ord ..

def sequence (hi : i < θ.ord) : Sequence (Cond _ T) (Carrier i) where
  occ := D.occurs
  ht := ht
  regular := regular T
  down := D.occurs_down hi
  unique := by
    intro p x y a b e
    rcases D.compare hi a b with k|k|k
    · exact k
    · exact ((lt_iff.mpr k.1).ne e).elim
    · exact ((lt_iff.mpr k.1).ne e.symm).elim
  high := by
    intro p j
    obtain ⟨q,l,x,m,h⟩ := D.covers hi p (embedCut (cuts i).hc j)
    exact ⟨q,l,x,m,(stamp_iff _ _).mp h⟩

theorem below (hi : i < θ.ord) {r s : Level} (a : (D.sequence hi).pick r p x)
    (b : (D.sequence hi).pick s p y) (lt : r < s) : frame.Below J x.val y.val := by
  have e := lt_iff.mp ((D.sequence hi).inc a b lt)
  rcases D.compare hi ((D.sequence hi).seen a) ((D.sequence hi).seen b) with h|h|h
  · exact (e.ne (congrArg (fun x => frame.height x.val) h)).elim
  · exact h
  exact (e.asymm h.1).elim

end Release
end Program
end
end PaperII.HighSecond
