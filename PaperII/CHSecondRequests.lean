import PaperII.CHSecondWriter

/-! # Bounding finite requests before choosing a sparse prescription -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

/-- Dense pairs with decided second component. -/
structure Node (T : Task P) where
  base : P
  data : Part
  yes : (T.valid data).atCond base

instance : Preorder (Node T) where
  le x y := x.base ≤ y.base ∧ x.data ≤ y.data
  le_refl _ := ⟨le_rfl,le_rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1,a.2.trans b.2⟩

def pack (e : Mix.Coding T.system E) (a : Node T) := Task.pair e a.base a.data

theorem pack_le (e : Mix.Coding T.system E) {a b : Node T} :
    e.order.le (pack e a) (pack e b) ↔ a ≤ b :=
  ⟨fun h => ⟨h.1,Task.pair_inv e b.yes h⟩,fun h => Task.pair_le e a.yes h.1 h.2⟩

def preimage (e : Mix.Coding T.system E) (A : Set (P × Option E)) : Set (Node T) :=
  {x | ∃ y ∈ A, e.order.le (pack e x) y}

theorem dense_preimage (e : Mix.Coding T.system E) {A : Set (P × Option E)}
    (h : @Prefix.Dense _ e.order A) : Prefix.Dense (preimage e A) := by
  intro a
  obtain ⟨x,l,k⟩ := h (pack e a)
  obtain ⟨q,_,s,v,t⟩ := Task.pairs e x
  exact ⟨⟨q,s,v⟩,(pack_le e).mp (e.order.le_trans _ _ _ t l),x,k,t⟩

def Goal (a : Node T) (β : I) (E : Set (Node T)) (u : Pattern) (b : Node T) :=
  b ≤ a ∧ b ∈ E ∧ β < b.data.top ∧
    ∀ i ∈ Prod.fst '' (u : Set (I × Piece)), a.data.top ≤ i →
      i < b.data.top ∧ b.data.words i = letter u i

variable (a : Node T) (β : I) (E : Set (Node T))

theorem finite_query (tot : Total P) (d : Dense E) (u : Pattern) (p : P) (l : p ≤ a.base) :
    ∃ b, Goal a β E u b ∧ b.base ≤ p := by
  let F := Prod.fst '' (u : Set (I × Piece))
  have fin : F.Finite := u.finite_toSet.image _
  obtain ⟨γ,h⟩ := Reading.bound ((fin.insert a.data.top).insert β).countable
  have i : a.data.top < γ := h _ (Or.inr (mem_insert _ _))
  have j : β < γ := h _ (mem_insert _ _)
  have m (k) (mk : k ∈ F) := h k (Or.inr (Or.inr mk))
  obtain ⟨q,k,t,e,z,g⟩ := T.length tot (Value.down _ l a.yes) γ i.le
  let w : Writer := fun r => if r ∈ F ∧ a.data.top ≤ r then letter u r else t.words r
  let y : Node T := ⟨q,part t.top w,T.change w F fin (fun r _ hr => ite_eq_right (fun v => hr v.1)) q g⟩
  have ya : y ≤ a := by
    refine ⟨k.trans l,e.1,?_⟩
    intro r rlt
    exact (read_part _ _ (rlt.trans_le e.1)).trans
      ((ite_eq_right (fun v => rlt.not_ge v.2)).trans (e.2 r rlt))
  obtain ⟨b,bq,mb⟩ := d y
  refine ⟨b,⟨bq.trans ya,mb,(j.trans_eq z.symm).trans_le bq.2.1,?_⟩,bq.1.trans k⟩
  intro r v rlt
  have ht := (m _ v).trans_eq z.symm
  exact ⟨ht.trans_le bq.2.1,(bq.2.2 r ht).trans
    ((read_part t.top w ht).trans (ite_eq_left ⟨v,rlt⟩))⟩

def Bounded (p : P) (ν : I) : Prop :=
  β < ν ∧ ∀ u : Pattern, (∀ x ∈ u, x.1 < ν) →
    ∃ b, Goal a β E u b ∧ p ≤ b.base ∧ b.data.top < ν

def demand (p : P) : Prop := ¬ Compatible p a.base ∨ ∃ ν, Bounded a β E p ν

theorem demand_dense (tot : Total P) (d : Dense E) : Dense {p | demand a β E p} := by
  intro p
  by_cases h : Compatible p a.base
  case neg => exact ⟨p,le_rfl,.inl h⟩
  obtain ⟨r,rp,ra⟩ := h
  let R (u : Pattern) (v : P) := ∃ b, Goal a β E u b ∧ v = b.base
  let D (u : Pattern) := {v : P | ¬ Compatible v a.base ∨ R u v}
  have dn (u) : Dense (D u) := by
    intro t
    by_cases k : Compatible t a.base
    · obtain ⟨v,vt,va⟩ := k
      obtain ⟨b,g,l⟩ := finite_query a β E tot d u v va
      exact ⟨b.base,l.trans vt,.inr ⟨b,g,rfl⟩⟩
    exact ⟨t,le_rfl,.inl k⟩
  let all (i : I) := Iic i ×ˢ (univ : Set Piece)
  have small (i) : (all i).Countable :=
    (Branches.segment_countable i).prod countable_univ
  let bound (u : Pattern) (v : P) :=
    if y : R u v then y.choose.data.top else β
  obtain ⟨q,l,M,c,m,k⟩ := batch tot r (all β) (small β) D dn
    (fun u v => all (bound u v)) (fun _ _ => small _)
  obtain ⟨z,hz⟩ := Reading.bound (c.image Prod.fst)
  let bad := {i : I | ∃ w, (i,w) ∉ M}
  have bz : z ∈ bad := ⟨piece (fun _ => false) 0,fun v =>
    lt_irrefl z (hz _ (mem_image_of_mem _ v))⟩
  obtain ⟨ν,⟨w,nw⟩,least⟩ := wellFounded_lt.has_min bad ⟨z,bz⟩
  have tall (i) (u : all i ⊆ M) : i < ν :=
    lt_of_not_ge fun e => nw (u ⟨e,mem_univ _⟩)
  refine ⟨q,l.trans rp,.inr ⟨ν,tall _ m,?_⟩⟩
  intro u lo
  obtain ⟨v,t,e,f⟩ := k u (by
    rintro ⟨i,x⟩ a'
    exact by_contra fun n => least _ ⟨x,n⟩ (lo _ a'))
  have ok : R u v := t.resolve_left (fun h => h ⟨q,e,l.trans ra⟩)
  have lt := tall _ f
  simp only [bound,dite_eq_left ok] at lt
  exact ⟨ok.choose,ok.choose_spec.1,e.trans_eq ok.choose_spec.2,lt⟩


end
end PaperII.CHSecond
