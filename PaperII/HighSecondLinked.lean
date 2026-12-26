import PaperII.HighSecondWidth

/-! # Large linked subfamilies of preparations and of boards

The threshold at a successor stage dominates the original continuum.
The common part has at most countably many coordinates. Fixing the
representatives on it needs no continuum hypothesis.
-/
namespace PaperII.HighSecond
open Set Cardinal Moore Moore.Branches Moore.Iteration Moore.Traces
open Continuum (Index)
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {κ θ : Cardinal.{0}}

open Continuum.Iteration.ListName (prod)
open Continuum (Compatible)

theorem sc_lt (j : O) : 𝔠 < Ground.a j := by
  have l : ℵ₀ ≤ Ground.τ j := (aleph0_lt_aleph_one.trans (Ground.mu_lt j)).le
  apply Order.lt_succ_iff.mpr
  rw [← two_power_aleph0]
  exact power_le_power_right (mk_bool.ge.trans (boolWidth l))

theorem a_pow (j : O) (ρ) (h : ρ < Ground.a j) : ρ ^ ℵ₀ < Ground.a j := by
  refine Order.lt_succ_iff.mpr ((power_le_power_right (Order.lt_succ_iff.mp h)).trans_eq ?_)
  rw [← power_mul,mul_eq_self le_rfl]

theorem linked {W : Type} (j : O) (big : Ground.a j ≤ #I)
    (sz : #W ≤ 𝔠) (sy : #Y ≤ 𝔠)
    (s : I → Set X) (sm : ∀ i, (s i).Countable) (f : I → X → W) (g : I → Y) :
    ∃ a : Set I, Ground.a j ≤ #a ∧ ∀ i ∈ a, ∀ k ∈ a, i ≠ k →
      g i = g k ∧ ∀ x ∈ s i ∩ s k, f i x = f k x := by
  have reg := Ground.regular_a j
  have hi := sc_lt j
  obtain ⟨r,t,sys,ht⟩ := ChainCondition.countable_system reg
    (aleph_one_le_continuum.trans_lt hi) (a_pow j) s big
    (fun i => le_aleph0_iff_set_countable.mpr (sm i))
  obtain ⟨k⟩ := mk_ne_zero_iff.mp (aleph0_pos.trans_le
    ((aleph0_lt_continuum.trans hi).le.trans ht)).ne'
  have le := le_aleph0_iff_set_countable.mpr ((sm k).mono (sys.1 k k.property))
  have cr : #(r → W) ≤ 𝔠 := by
    rw [mk_arrow,lift_id,lift_id]
    exact (power_le_power_right sz).trans
      ((power_le_power_left (aleph0_pos.trans aleph0_lt_continuum).ne' le).trans_eq continuum_power_aleph0)
  obtain ⟨a,ha,e⟩ := Iteration.thin reg ht
    ((prod aleph0_lt_continuum.le sy cr).trans_lt hi)
    (fun i : t => (g i,fun x : r => f i x))
  refine ⟨Subtype.val '' a,ha.trans_eq (mk_image_eq Subtype.val_injective).symm,?_⟩
  rintro _ ⟨i,mi,rfl⟩ _ ⟨l,ml,rfl⟩ ne
  obtain ⟨h,d⟩ := Prod.mk.inj (e _ mi _ ml)
  exact ⟨h,fun x mx => congrFun d ⟨x,sys.2 _ i.property _ l.property ne mx⟩⟩

theorem Prep.linked_set [Preorder Y] (j : O) (big : Ground.a j ≤ #I) (sy : #Y ≤ 𝔠)
    (p : I → Prep X Y) :
    ∃ a : Set I, Ground.a j ≤ #a ∧ ∀ i ∈ a, ∀ k ∈ a, i ≠ k → Compatible (p i) (p k) := by
  obtain ⟨a,h,eq⟩ := linked j big twigWidth sy (fun i => (p i).active) (fun i => (p i).support)
    (fun i => (p i).tree) (fun i => (p i).aux)
  refine ⟨a,h,?_⟩
  intro i mi k mk ne
  obtain ⟨y,e⟩ := eq i mi k mk ne
  let f : State X := fun x => if x ∈ (p i).active then (p i).tree x else (p k).tree x
  have fm : {x | first < (f x).len}.Countable := by
    apply ((p i).support.union (p k).support).mono
    intro x m
    by_cases l : x ∈ (p i).active
    · exact Or.inl l
    exact Or.inr (by simpa [f,l] using m)
  refine ⟨⟨(p i).aux,f,fm⟩,⟨le_rfl,?_⟩,⟨y.le,?_⟩⟩
  · intro x
    change ((p i).tree x).Near (f x)
    unfold f
    split
    · exact .refl _
    rename_i no
    rw [off no]
    exact (Twig.root_same _).near
  intro x
  change ((p k).tree x).Near (f x)
  unfold f
  split
  · rename_i m
    by_cases r : x ∈ (p k).active
    · rw [e _ ⟨m,r⟩]
      exact .refl _
    rw [off r]
    exact (Twig.root_same _).near
  exact .refl _

def slice (p : Board X) (x : X) : Finset (Bool × Mark) :=
  (p.data.filter fun a => a.1 = x).image Prod.snd

theorem sliced {p : Board X} {a} : a.2 ∈ slice p a.1 ↔ a ∈ p.data := by
  simp only [slice,Finset.mem_image,Finset.mem_filter]
  exact ⟨fun ⟨b,⟨m,e⟩,h⟩ => (Prod.ext e h : b = a) ▸ m,fun h => ⟨a,⟨h,rfl⟩,rfl⟩⟩

theorem board_linked (j : O) (big : Ground.a j ≤ #I) (p : I → Board X) :
    ∃ a : Set I, Ground.a j ≤ #a ∧ ∀ i ∈ a, ∀ k ∈ a, i ≠ k → Compatible (p i) (p k) := by
  have inf : ℵ₀ ≤ (𝔠 : Cardinal.{0}) := aleph0_lt_continuum.le
  obtain ⟨a,h,eq⟩ := linked j big (countFin inf (prod inf (boolWidth inf) markWidth))
    (boolWidth inf) (fun i => (p i).sites) (fun i => (p i).sites.finite_toSet.countable)
    (fun i => slice (p i)) (fun _ => true)
  refine ⟨a,h,?_⟩
  intro i mi k mk ne
  have e := (eq i mi k mk ne).2
  have step (x) (m : x ∈ (p i).data) (y) (l : y ∈ (p k).data) (r : x.1 = y.1) :
      x ∈ (p k).data := by
    rw [← sliced,← e x.1 ⟨Packet.admits m,by rw [r]; exact Packet.admits l⟩]
    exact sliced.mpr m
  have ok : ∀ x ∈ (p i).data ∪ (p k).data, ∀ y ∈ (p i).data ∪ (p k).data,
      x.1 = y.1 → x.2.1 = y.2.1 ∧ Mark.link x.2.2 y.2.2 := by
    intro x m y l r
    rcases Finset.mem_union.mp m with m|m <;> rcases Finset.mem_union.mp l with l|l
    · exact (p i).valid x m y l r
    · exact (p k).valid x (step x m y l r) y l r
    · exact (p k).valid x m y (step y l x m r.symm) r
    exact (p k).valid x m y l r
  exact ⟨⟨_,ok⟩,Finset.subset_union_left,Finset.subset_union_right⟩

end
end PaperII.HighSecond
