import Neutral.PrefixOrder

/-! Bound a dense query on the two-step order before taking the
finite intersection with the external sparse set. The totality
hypothesis is on P alone. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P}
abbrev Pattern := Finset (I × Piece)

def letter (u : Pattern) (i : I) :=
  if h : ∃ x, (i,x) ∈ u then h.choose else piece (fun _ => false) 0

def Goal (a : Pair N) (β : I) (E : Set (Pair N)) (u : Pattern) (b : Pair N) :=
  b ≤ a ∧ b ∈ E ∧ β < b.data.top ∧
    ∀ i ∈ Prod.fst '' (u : Set (I × Piece)), a.data.top ≤ i →
      i < b.data.top ∧ b.data.words i = letter u i

variable (a : Pair N) (β : I) (E : Set (Pair N))

theorem finite_query (tot : Total P) (d : Dense E) (u : Pattern) (p : P) (l : p ≤ a.base) :
    ∃ b, Goal a β E u b ∧ b.base ≤ p := by
  let F := Prod.fst '' (u : Set (I × Piece))
  have fin : F.Finite := u.finite_toSet.image _
  obtain ⟨γ,h⟩ := Reading.bound ((fin.insert a.data.top).insert β).countable
  have i : a.data.top < γ := h _ (Or.inr (mem_insert _ _))
  have j : β < γ := h _ (mem_insert _ _)
  have m (k) (mk : k ∈ F) := h k (Or.inr (Or.inr mk))
  obtain ⟨q,k,t,e,z,g⟩ := length N tot (lower N a.yes l) γ i.le
  let w : Writer := fun r => if r ∈ F ∧ a.data.top ≤ r then letter u r else t.words r
  let y : Pair N := ⟨q,part t.top w,edit N g w F fin (fun r _ hr => ite_eq_right (fun v => hr v.1))⟩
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
end Neutral.ListStep.Prefix
