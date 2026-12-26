import Neutral.Shard
import Neutral.SamplePass
/-! Reading the filter after the forcing. The full carrier now has
size ω₁. This argument does not need an old cardinal to stay regular. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Cardinal Ordinal Set
open scoped Classical
noncomputable section
variable {a b c : O} {R : Request}

namespace Shard
variable {hc : ω₁ < c} {G : Set (Shard R a b hc)}
section
variable {F : I → Set c.ToType} (shape : ∀ i, Shape (F i))
    (strict : ∀ i j, i < j → Ahead a b (F i) (F j))
    (cont : ∀ δ, Limit δ → ∀ x ∈ F δ, ∃ i < δ, x ∈ F i) {k : O}

include shape strict hc in
theorem cut_mu {i j : I} (l : i < j) : CutBound (F i) (F j) ω₁ := by
  let x : I := ToType.mk ⟨otp (F i) ω₁,(shape i).initial.1⟩
  have e : (up hc.le x).toOrd.val = otp (F i) ω₁ :=
    (up_val hc.le x).trans (by simp [x,ToType.toOrd])
  have u := e.trans_lt (shape i).initial.1
  refine ⟨_,⟨((shape j).initial.2 _ u).mpr (e.trans_lt (strict _ _ l).height),u⟩,?_⟩
  intro y m
  rw [e]
  exact ((shape i).initial.2 _ m.2).mp m.1

include shape cont in
theorem limit_index (bound : ∀ i j, i < j → CutBound (F i) (F j) k)
    (δ : I) (l : Limit δ) : ValidIndex (otp (F δ) k) := by
  obtain ⟨i,h⟩ := l.1
  obtain ⟨y,hy,_⟩ := bound i δ h
  have p := typein_lt_type LT.lt (⟨y,hy⟩ : proj (F δ) k)
  refine ⟨count_otp (shape δ).small _,Ordinal.isSuccLimit_iff.mpr
    ⟨(lt_of_le_of_lt zero_le p).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩⟩
  intro ξ v
  obtain ⟨x,rfl⟩ := typein_surj (α := ↥(proj (F δ) k)) LT.lt v
  obtain ⟨j,r,q⟩ := cont δ l _ x.property.1
  obtain ⟨z,u,b⟩ := bound j δ r
  let w : proj (F δ) k := ⟨z,u⟩
  have g : x < w := ToType.mk.symm.lt_iff_lt.mp (b _ ⟨q,x.property.2⟩)
  exact (Order.succ_le_of_lt ((typein_lt_typein LT.lt).mpr g)).trans_lt (typein_lt_type _ w)


end
theorem Generic.solution (g : Generic G) (ma : ω₁ < a) (ab : a < b) (bc : b < c) :
    Nonempty (Solution R a b c) := by
  obtain ⟨F,e⟩ := join g.dir
  have shape (i) : Shape (F i) := by
    obtain ⟨p,m,u⟩ := g.high i
    rw [e p m _ u]
    exact p.shape i u
  have strict (i j) (l : i < j) : Ahead a b (F i) (F j) := by
    obtain ⟨p,m,u⟩ := g.high j
    rw [e p m _ (l.le.trans u),e p m _ u]
    exact p.strict j u i l
  have full (x) : ∃ i, x ∈ F i := by
    obtain ⟨p,m,u⟩ := g.full x
    exact ⟨p.top,by rwa [e p m _ le_rfl]⟩
  have cont (δ) (l : Limit δ) (x) (h : x ∈ F δ) : ∃ i < δ, x ∈ F i := by
    obtain ⟨p,m,u⟩ := g.high δ
    rw [e p m _ u] at h
    obtain ⟨i,k,t⟩ := p.cont δ u l x h
    exact ⟨i,k,by rwa [e p m _ (k.le.trans u)]⟩
  have small : c < ω_ 2 := by
    rw [← ord_aleph,lt_ord,← mk_toType]
    have card : #(⋃ i, F i) ≤ ℵ₁ := by
      apply (mk_iUnion_le F).trans
      rw [Branches.level_card]
      refine le_trans (mul_le_mul' le_rfl ?_) (mul_eq_self aleph0_lt_aleph_one.le).le
      exact ciSup_le' fun i => (mk_le_aleph0_iff.mpr (shape i).small.to_subtype).trans
        aleph0_lt_aleph_one.le
    rw [show (⋃ i, F i) = Set.univ from eq_univ_of_forall fun x => mem_iUnion.mpr (full x),
      mk_univ] at card
    exact card.trans_lt (aleph_lt_aleph.mpr (one_lt_two : (1 : O) < 2))
  have mono : Monotone F := fun i j k =>
    (eq_or_lt_of_le k).elim (fun t => (congrArg F t).le) (fun h => (strict i j h).sub)
  refine ⟨ma,ab,bc,small,⟨F,mono,fun i => (shape i).small,full,cont⟩,
    fun i => (shape i).initial,fun i j l => (strict i j l).height,?_,?_,?_⟩
  · intro δ l
    exact ⟨limit_index shape cont (fun _ _ h => cut_mu (hc := hc) shape strict h) _ l,
      limit_index shape cont (fun i j h => (strict i j h).first) _ l,
      limit_index shape cont (fun i j h => (strict i j h).second) _ l,
      limit_index shape cont (fun i j h => (strict i j h).third) _ l⟩
  · exact fun i j h => ⟨(strict i j h).first,(strict i j h).second,(strict i j h).third⟩
  intro δ l n
  obtain ⟨p,m,u⟩ := g.high δ
  obtain ⟨i,k,h⟩ := p.tail δ u l n
  refine ⟨i,k,fun j t o => ?_⟩
  dsimp only
  rw [e p m _ u,e p m _ (t.le.trans u)]
  exact h j t o

def Arrives (R : Request) :=
  ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧
    ∃ (hc : ω₁ < c) (G : Set (Shard R a b hc)), Generic G

theorem supplied (h : ∀ d : Deck, ∀ v : d.Valid, Arrives (d.request v)) : Solves := by
  apply Deck.solves
  intro d v
  obtain ⟨a,b,c,ma,ab,bc,_,_,g⟩ := h d v
  exact ⟨a,b,c,g.solution ma ab bc⟩

end Shard
end
end Neutral.Compact
