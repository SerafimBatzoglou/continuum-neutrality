import Neutral.PrefixName

/-! The dense two-step order where the second name is decided to
be a ground fragment. Its membership test quantifies over all further
row decisions of the prefix. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section

structure Part where
  top : I
  value : Iio top → Piece

def Part.words (s : Part) (i : I) : Piece :=
  if h : i < s.top then s.value ⟨i,h⟩ else piece (fun _ => false) 0

def part (d : I) (w : Writer) : Part := ⟨d,fun i => w i.val⟩

theorem read_part (d : I) (w : Writer) {i : I} (l : i < d) : (part d w).words i = w i :=
  dite_eq_left l

instance : Preorder Part where
  le t s := s.top ≤ t.top ∧ ∀ i < s.top, t.words i = s.words i
  le_refl _ := ⟨le_rfl,fun _ _ => rfl⟩
  le_trans _ _ _ a b := ⟨b.1.trans a.1,fun i l => (a.2 _ (l.trans_le b.1)).trans (b.2 i l)⟩

variable {P : Type} [Preorder P] (N : Input P) {s t : Part} {p q : P}

def Allows (p : P) (s : Part) :=
  ∀ δ ≤ s.top, AtLimit δ → ∀ r ≤ p, ∀ y : Row δ,
    N.fixes r y → Success y.1 s.words y.2

theorem lower (a : Allows N p s) (l : q ≤ p) : Allows N q s :=
  fun d m h r k => a d m h r (k.trans l)

theorem shorten (a : Allows N p t) (l : t ≤ s) : Allows N p s := by
  intro d m h r k y b
  exact same_tail _ (a d (m.trans l.1) h r k y b)
    ⟨0,fun n _ => (l.2 _ ((y.1.low n).trans_le m)).symm⟩

theorem length (tot : Total P) (a : Allows N p s) (β : I) (l : s.top ≤ β) :
    ∃ q ≤ p, ∃ t ≤ s, t.top = β ∧ Allows N q t := by
  let J := {δ : I | s.top < δ ∧ δ ≤ β ∧ AtLimit δ}
  have : Countable J := ((Branches.segment_countable β).mono
    (show J ⊆ Iic β from fun _ h => h.2.1)).to_subtype
  obtain ⟨q,k,hit⟩ := together tot
    (fun j : J => {r | ∃ y : Row j.val, N.fixes r y})
    (fun j => N.decide tot j.property.2.2) p
  have decide (j : J) : ∃ y : Row j.val, N.fixes q y := by
    obtain ⟨r,⟨y,f⟩,qr⟩ := hit j
    exact ⟨y,N.down qr f⟩
  choose y f using decide
  obtain ⟨w,e,g⟩ := extend_many (J := J) (d := Subtype.val) Subtype.val_injective
    (fun j => (y j).1) s.top (fun j => j.property.1) (fun j => (y j).2) s.words
  refine ⟨q,k,part β w,⟨l,fun i m => (read_part _ _ (m.trans_le l)).trans (e i m)⟩,rfl,?_⟩
  intro d m h r b x u
  apply same_tail x.1 (f := w) _ ⟨0,fun n _ => read_part _ _ ((x.1.low n).trans_le m)⟩
  rcases le_or_gt d s.top with v|v
  · exact same_tail _ (a d v h r (b.trans k) x u)
      ⟨0,fun n _ => e _ ((x.1.low n).trans_le v)⟩
  let j : J := ⟨d,v,m,h⟩
  have eq : y j = x := N.unique h (N.down b (f j)) u
  exact eq ▸ g j

theorem edit (a : Allows N p s) (w : Writer) (F : Set I) (fin : F.Finite)
    (e : ∀ i < s.top, i ∉ F → w i = s.words i) : Allows N p (part s.top w) := by
  intro δ l h r k y m
  obtain ⟨n,b⟩ := finite_tail y.1 fin
  refine same_tail _ (a _ l h _ k _ m) ⟨n,?_⟩
  intro i hi
  have t := (y.1.low i).trans_le l
  exact (read_part _ _ t).trans (e _ t (b i hi))

structure Pair (N : Input P) where
  base : P
  data : Part
  yes : Allows N base data

instance : Preorder (Pair N) where
  le x y := x.base ≤ y.base ∧ x.data ≤ y.data
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans b.2⟩

end
end Neutral.ListStep.Prefix
