import PaperII.CHSecondRows
import Neutral.Widths

/-! # Reading a countable diagram of the filtration -/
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

structure Address where
  a : O
  b : O
  c : O
  mu : ω₁ < a
  ab : a < b
  bc : b < c

namespace Address
variable (A : Address)

def first : A.c.ToType := ToType.mk ⟨A.a,A.ab.trans A.bc⟩
def second : A.c.ToType := ToType.mk ⟨A.b,A.bc⟩
def middle : A.c.ToType := ToType.mk ⟨ω₁,A.mu.trans (A.ab.trans A.bc)⟩
def idAt (i : I) : A.c.ToType := embedCut (A.mu.trans (A.ab.trans A.bc)) i

@[simp] theorem first_eq : grd A.c A.first = A.a := by simp [grd,first,ToType.toOrd]
@[simp] theorem second_eq : grd A.c A.second = A.b := by simp [grd,second,ToType.toOrd]
@[simp] theorem middle_eq : grd A.c A.middle = ω₁ := by simp [grd,middle,ToType.toOrd]
@[simp] theorem id_eq (i : I) : grd A.c (A.idAt i) = lv i := by
  simp [idAt,grd,embedCut,ToType.toOrd,lv]
end Address

theorem limit_above (i : I) : ∃ ν : I, AtLimit ν ∧ i < ν := by
  have h : lv i + ω < ω₁ := by
    rw [← ord_aleph,lt_ord]
    rw [Ordinal.card_add]
    have a : (lv i).card ≤ ℵ₀ := (not_lt.mp fun k =>
      (lt_ord.mp (show lv i < (ℵ₁ : K).ord by rw [ord_aleph]; exact lv_lt _)).not_ge
        (aleph_one_le_iff.mpr k))
    rw [Ordinal.card_omega0]
    exact (add_le_of_le le_rfl a le_rfl).trans_lt aleph0_lt_aleph_one
  exact ⟨lev _,(show Order.IsSuccLimit (lv (lev (lv i + ω))) by
    rw [lv_lev h]; exact isSuccLimit_add _ isSuccLimit_omega0),
    (lv_ord ..).mp (by rw [lv_lev h]; exact lt_add_of_pos_right _ omega0_pos)⟩

variable {A : Address} {ν : I}

structure Diagram (A : Address) (δ : I) where
  ν : I
  lim : AtLimit ν
  seq : Ladder ν
  node : Set A.c.ToType
  high : A.idAt δ ∈ node
  x : ℕ → A.c.ToType
  full : node = range x
  zero : x 0 = A.middle
  one : x 1 = A.first
  two : x 2 = A.second
  rows : ℕ → Set A.c.ToType

def Diagram.real (D : Diagram A δ) : Word := fun k =>
  let (i,j) := Nat.unpair k
  Decidable.decide (if j % 2 = 0 then D.x i < D.x (j / 2) else D.x i ∈ D.rows (j / 2))

theorem Diagram.lt (D : Diagram A δ) (i n : ℕ) :
    D.x i < D.x n ↔ D.real (Nat.pair i (n+n)) = true := by
  simp only [real,Nat.unpair_pair,decide_eq_true_eq]
  rw [ite_eq_left (show (n+n)%2 = 0 by omega),show (n+n)/2 = n by omega]

theorem Diagram.row (D : Diagram A δ) (i n : ℕ) :
    D.x i ∈ D.rows n ↔ D.real (Nat.pair i (n+n+1)) = true := by
  simp only [real,Nat.unpair_pair,decide_eq_true_eq]
  rw [ite_eq_right (show (n+n+1)%2 ≠ 0 by omega),show (n+n+1)/2 = n by omega]

def Diagram.Realizes (D : Diagram A δ) (X : Data P) (p : P) :=
  Fixed X p D.ν D.node ∧ ∀ n, Fixed X p (D.seq.seq n) (D.rows n)

theorem Diagram.Realizes.down {D : Diagram A δ} (h : D.Realizes X p) (l : q ≤ p) :
    D.Realizes X q := ⟨h.1.down l,fun n => (h.2 n).down l⟩

theorem label (A : Address) {S : Set A.c.ToType} (count : S.Countable)
    (m : A.middle ∈ S) (a : A.first ∈ S) (b : A.second ∈ S) :
    ∃ x : ℕ → A.c.ToType, S = range x ∧ x 0 = A.middle ∧ x 1 = A.first ∧ x 2 = A.second := by
  obtain ⟨f,e⟩ := count.exists_eq_range ⟨_,m⟩
  let x : ℕ → A.c.ToType
    | 0 => A.middle
    | 1 => A.first
    | 2 => A.second
    | n+3 => f n
  refine ⟨x,?_,rfl,rfl,rfl⟩
  apply Subset.antisymm
  · rintro y h
    obtain ⟨n,rfl⟩ := (show y ∈ range f from e ▸ h)
    exact ⟨n+3,rfl⟩
  rintro _ ⟨n,rfl⟩
  match n with
  | 0 => exact m
  | 1 => exact a
  | 2 => exact b
  | n+3 => exact e.symm ▸ mem_range_self _

theorem draw (tot : Total P) (h : (filtration X A.a A.b A.c).atCond p) (δ : I) :
    ∃ q ≤ p, ∃ D : Diagram A δ, D.Realizes X q := by
  obtain ⟨r,d,i,m⟩ := cover h A.middle
  obtain ⟨r₁,k,j,u⟩ := cover (Value.down _ d h) A.first
  obtain ⟨r₂,g,l,v⟩ := cover (Value.down _ (k.trans d) h) A.second
  obtain ⟨r₃,e,w,z⟩ := cover (Value.down _ (g.trans (k.trans d)) h) (A.idAt δ)
  obtain ⟨ν,lim,hi⟩ := limit_above (max (max i j) (max l w))
  obtain ⟨⟨mi,ji⟩,li,wi⟩ := (and_congr max_lt_iff max_lt_iff).mp (max_lt_iff.mp hi)
  have l₃ := e.trans (g.trans (k.trans d))
  obtain ⟨s,b,S,c,t⟩ := node tot (Value.down _ l₃ h) ν
  have hs := b.trans l₃
  have h₀ := Value.down _ hs h
  have high := (t _).get (mono h₀ wi.le (Value.down _ b z))
  obtain ⟨x,f,a₀,a₁,a₂⟩ := label A c
    ((t _).get (mono h₀ mi.le (Value.down _ (b.trans (e.trans (g.trans k))) m)))
    ((t _).get (mono h₀ ji.le (Value.down _ (b.trans (e.trans g)) u)))
    ((t _).get (mono h₀ li.le (Value.down _ (b.trans e) v)))
  obtain ⟨C,gC⟩ := ladder_exists
  let L := points C gC lim
  let B (n : ℕ) := {q : P | ¬ Compatible q s ∨
    ∃ Y : Set A.c.ToType, Fixed X q (L.seq n) Y}
  have ds (n) : Prefix.Dense (B n) := by
    intro q
    by_cases r : Compatible q s
    · obtain ⟨y,yy,ys⟩ := r
      obtain ⟨v,w,Y,_,u⟩ := node tot (Value.down _ ys h₀) (L.seq n)
      exact ⟨v,w.trans yy,.inr ⟨Y,u⟩⟩
    exact ⟨q,le_rfl,.inl r⟩
  obtain ⟨q,y,j⟩ := together tot B ds s
  have ex (n) : ∃ Y : Set A.c.ToType, Fixed X q (L.seq n) Y := by
    obtain ⟨r,b,o⟩ := j n
    obtain ⟨Y,m⟩ := b.resolve_left (not_not.mpr ⟨q,o,y⟩)
    exact ⟨Y,m.down o⟩
  choose Y z using ex
  exact ⟨q,y.trans hs,⟨ν,lim,L,S,high,x,f,a₀,a₁,a₂,Y⟩,t.down y,z⟩

end Filter

end
end PaperII.CHSecond
