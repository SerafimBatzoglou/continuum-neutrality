import Neutral.EntriesOut
/-! Uniformize a dense requirement on a closed times ccc product.
The first coordinates of the maximal family form a chain. -/
namespace Neutral.Split
open Moore Moore.Branches Moore.Fiber Moore.PhiTree Set
open Continuum (CCC Compatible Incompatible)
open scoped Classical
noncomputable section
variable {P D : Type} [Preorder P] [Preorder D]

def Closed (D : Type) [Preorder D] :=
  ∀ s : Set D, s.Nonempty → s.Countable → IsChain (· ≤ ·) s → ∃ d, ∀ a ∈ s, d ≤ a

theorem Closed.prod (cl : Closed D) : Closed (D × D) := by
  intro s n c h
  have aux (f : D × D → D) (m : Monotone f) : ∃ d, ∀ a ∈ s, d ≤ f a := by
    obtain ⟨d,l⟩ := cl (f '' s) (n.image _) (c.image _) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
      exact (h hx hy (fun e => ne (congrArg _ e))).imp (@m _ _) (@m _ _))
    exact ⟨d,fun a b => l _ ⟨a,b,rfl⟩⟩
  obtain ⟨a,u⟩ := aux Prod.fst (fun _ _ k => k.1)
  obtain ⟨b,v⟩ := aux Prod.snd (fun _ _ k => k.2)
  exact ⟨(a,b),fun i m => ⟨u _ m,v _ m⟩⟩

theorem uniform (cl : Closed D) (cc : CCC P) (d : D) (p : P) (H : D → P → Prop)
    (dense : ∀ a ≤ d, ∀ q ≤ p, ∃ b ≤ a, ∃ r ≤ q, H b r) :
    ∃ b ≤ d, ∃ s : Set (D × P), s.Countable ∧
      (∀ x ∈ s, b ≤ x.1 ∧ H x.1 x.2) ∧ ∀ q ≤ p, ∃ x ∈ s, Compatible q x.2 := by
  let R (x y : D × P) := (x.1 ≤ y.1 ∨ y.1 ≤ x.1) ∧ Incompatible x.2 y.2
  let S := {s : Set (D × P) | (∀ x ∈ s, x.1 ≤ d ∧ H x.1 x.2) ∧ s.Pairwise R}
  have upper : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ s ∈ S, ∀ u ∈ c, u ⊆ s := by
    intro c sub lin
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ h => subset_sUnion_of_mem h⟩
    · intro x m
      obtain ⟨s,u,v⟩ := mem_sUnion.mp m
      exact (sub u).1 x v
    intro x m y n ne
    obtain ⟨s,u,v⟩ := mem_sUnion.mp m
    obtain ⟨t,w,j⟩ := mem_sUnion.mp n
    obtain ⟨a,l,f,g⟩ := lin.directedOn s u t w
    exact (sub l).2 (f v) (g j) ne
  obtain ⟨s,⟨sub,anti⟩,maxi⟩ := zorn_subset S upper
  have count : s.Countable := by
    by_contra u
    have := subtype_uncountable u
    obtain ⟨x,y,l,k⟩ := ccc_pair cc (fun x : s => x.val.2)
    exact (anti x.property y.property fun e => l (Subtype.ext e)).2 k
  have low : ∃ b ≤ d, ∀ x ∈ s, b ≤ x.1 := by
    rcases s.eq_empty_or_nonempty with e|n
    · exact ⟨d,le_rfl,by simp [e]⟩
    obtain ⟨b,l⟩ := cl (Prod.fst '' s) (n.image _) (count.image _) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne
      exact (anti hx hy fun e => ne (congrArg _ e)).1)
    obtain ⟨x,hx⟩ := n
    exact ⟨b,(l _ ⟨x,hx,rfl⟩).trans (sub x hx).1,fun y hy => l _ ⟨y,hy,rfl⟩⟩
  obtain ⟨b,l,t⟩ := low
  refine ⟨b,l,s,count,fun x m => ⟨t x m,(sub x m).2⟩,?_⟩
  intro q k
  by_contra! no
  obtain ⟨a,i,r,j,h⟩ := dense b l q k
  have ne (x) (m : x ∈ s) : Incompatible r x.2 := by
    rintro ⟨z,e,f⟩
    exact no x m ⟨z,e.trans j,f⟩
  have ok : insert (a,r) s ∈ S := by
    constructor
    · rintro x (rfl|m)
      · exact ⟨i.trans l,h⟩
      exact sub x m
    refine pairwise_insert.mpr ⟨anti,fun x m _ => ⟨⟨.inl (i.trans (t x m)),ne x m⟩,
      .inr (i.trans (t x m)),?_⟩⟩
    rintro ⟨z,e,f⟩
    exact ne x m ⟨z,f,e⟩
  exact no _ (maxi ok (subset_insert _ _) (mem_insert _ _)) ⟨r,j,le_rfl⟩

theorem common {s : Set Level} (c : s.Countable) : ∃ j, ∀ i ∈ s, i ≤ j := by
  have := level_uncountable
  obtain ⟨j,m⟩ := not_subset.mp (fun e => not_countable_univ
    ((c.biUnion fun i _ => segment_countable i).mono e))
  exact ⟨j,fun i h => (lt_of_not_ge fun a => m.2 (mem_iUnion₂.mpr ⟨i,h,a⟩)).le⟩

end
end Neutral.Split
