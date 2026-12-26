import PaperII.HighRandomCodes
import PaperII.HighPathRectList

/-!
# Closed blocks add no event codes

A countable sequence of labels read after the closed order is
decided on a dense collection of rectangles by one old code with
the same countable bound on its possible entries.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

namespace Rain
open Moore Moore.Branches Moore.PhiTree Cardinal Filter Neutral.Local
open PaperII.HighRandom
variable {A : Block P X} {p q : P} {u v : P × X} {a b : X} {κ : K}
  {r s : Cond P Y}

def Lifts [Nonempty Y] (A : Block P X) (p : P) (a : X)
    (n : @Mix.Name _ Y A.order) (m : Mix.Name P Y) :=
  let _ := A.order
  ∀ᶠ G in generic (p,a), read n G = read m (push A.projection G)

theorem one [Nonempty Y] (A : Block P X) (p : P) (a : X) (n : @Mix.Name _ Y A.order) :
    let _ := A.order
    ∃ b, ∃ m : Mix.Name P Y, A.order.le (p,b) (p,a) ∧ Lifts A p b n m ∧
      ∀ y r, (m.val y).atCond r →
        y = Classical.arbitrary Y ∨ ∃ q, (n.val y).atCond q := by
  let _ := A.order
  let R (q : P) (b : X) := (q,b) ≤ (q,a) ∧ ∃ y, (n.val y).atCond (q,b)
  have down (t r : P) (x y : X) (l : r ≤ t) (_ : (r,x) ≤ (r,y)) (g : (r,y) ≤ (r,x))
      (h : R t x) : R r y := by
    obtain ⟨w,z,d⟩ := h
    exact ⟨g.trans (A.lower l w),z,Value.down _ (g.trans (A.same l _)) d⟩
  obtain ⟨b,e⟩ := A.choose_dense p R down (by
    intro t _
    obtain ⟨⟨s,x⟩,m,z,u⟩ := n.total (t,a)
    exact ⟨s,A.base m,x,A.restrict m,z,u⟩)
  let H (y : Y) (r : P) := (n.val y).atCond (r,b) ∨
    (∀ q ≤ r, ∀ y, ¬ (n.val y).atCond (q,b)) ∧ y = Classical.arbitrary Y
  have dn {y r s} (k : s ≤ r) (f : H y r) : H y s :=
    f.imp (Value.down _ (A.same k _)) fun t => ⟨fun _ l => t.1 _ (l.trans k),t.2⟩
  have eq {y z r} (i : H y r) (j : H z r) : y = z := by
    rcases i with i|⟨i,rfl⟩ <;> rcases j with j|⟨j,rfl⟩
    · exact n.single _ _ _ i j
    · exact (j r le_rfl _ i).elim
    · exact (i r le_rfl _ j).elim
    rfl
  let M (y : Y) := Value.close (H y)
  have yes (r y) (i : H y r) : (M y).atCond r := fun t k => ⟨t,le_rfl,dn k i⟩
  have single (r x y) (i : (M x).atCond r) (j : (M y).atCond r) : x = y := by
    obtain ⟨t,k,h⟩ := i r le_rfl
    obtain ⟨v,w,g⟩ := j t k
    exact eq (dn w h) g
  have all (r) : ∃ q ≤ r, ∃ x, (M x).atCond q := by
    by_cases h : ∃ q ≤ r, ∃ y, (n.val y).atCond (q,b)
    · obtain ⟨q,l,y,d⟩ := h
      exact ⟨q,l,y,yes q _ (.inl d)⟩
    push Not at h
    exact ⟨r,le_rfl,_,yes r _ (.inr ⟨h,rfl⟩)⟩
  let m : Mix.Name P Y := ⟨M,single,all⟩
  intro _
  refine ⟨b,m,A.regular _ _ _ ?_,?_,?_⟩
  · intro q l
    obtain ⟨r,k,j,_⟩ := e q l
    exact ⟨r,k,j⟩
  · apply local_generic
    intro u l
    obtain ⟨r,k,_,y,g⟩ := e _ (A.base l)
    have v : (r,u.2) ≤ (r,b) := A.lower k l
    have a : (m.val y).atCond r := yes _ _ (.inl g)
    refine ⟨_,A.same k u.2,?_⟩
    filter_upwards [read_at (Value.down _ v g),
      (HighRandom.projection A.projection (r,u.2)).eventually (read_at a)] with G c d
    exact c.trans d.symm
  intro y r k
  obtain ⟨q,_,g|⟨_,d⟩⟩ := k r le_rfl
  · exact .inr ⟨_,g⟩
  exact .inl d

theorem closed (A : Block P X) (c : A.Closed) (e : @Event _ Y A.order) (h : @Limited _ _ A.order e)
    (p : P) (a : X) :
    let _ := A.order
    ∃ b, ∃ f : Event P Y, (p,b) ≤ (p,a) ∧ Limited f ∧
      ∀ᶠ G in generic (p,b), eval e G = eval f (push A.projection G) := by
  let _ := A.order
  let _ := cut_nonempty Y
  intro _
  choose y g l m w using fun n x => one A p x (e n)
  let x := Nat.rec (motive := fun _ => X) a y
  have k (n) : (p,x (n+1)) ≤ (p,x n) := l n (x n)
  obtain ⟨b,u⟩ := c p x k
  let f (n : ℕ) := g n (x n)
  have sm : Limited f := by
    apply (h.insert (Classical.arbitrary _)).mono
    rintro t ⟨n,r,d⟩
    rcases w n (x n) t r d with i|⟨s,t⟩
    · exact .inl i
    exact .inr ⟨n,s,t⟩
  have agree (n) : ∀ᶠ G in generic (p,b), read (e n) G = read (f n) (push A.projection G) :=
    Filter.Eventually.filter_mono (generic_mono (u (n+1))) (m n (x n))
  have z : (p,b) ≤ (p,a) := u 0
  refine ⟨b,f,z,sm,?_⟩
  filter_upwards [eventually_countable_forall.mpr agree] with G k
  unfold eval
  apply congrArg (Neutral.Random.fromCuts (J := Y))
  funext n
  exact k n

theorem reflect {R : Type} [Preorder R] (π : Projection R P) {f : Point P → Prop}
    (h : Located f) (r : R) :
    (∀ᶠ G in generic r, f (push π G)) ↔ ∀ᶠ G in generic (π.proj r), f G := by
  refine ⟨fun d => ?_,(HighRandom.projection π r).eventually⟩
  by_contra k
  obtain ⟨p,l,z⟩ := h.obtain k
  obtain ⟨s,m,n⟩ := π.lift r _ l
  obtain ⟨G,a,b⟩ := ((d.filter_mono (generic_mono m)).and
    ((HighRandom.projection π s).eventually (z.filter_mono (generic_mono n)))).exists
  exact b a

end Rain

end
end PaperII.HighPath
