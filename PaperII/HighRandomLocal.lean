import PaperII.HighRandomHeader

/-! # Locally decided data and projections -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}

open Neutral

def force (h : Point P → Prop) : Value P where
  atCond p := ∀ᶠ G in generic p, h G
  down l e := e.filter_mono (generic_mono l)
  regular e := local_generic e

def Located (f : Point P → X) :=
  ∀ p : P, ∃ q ≤ p, ∃ x, ∀ᶠ G in generic q, f G = x

theorem located_read [Nonempty X] (n : Mix.Name P X) : Located (read n) := by
  intro p
  obtain ⟨q,l,x,h⟩ := n.total p
  exact ⟨q,l,x,read_at h⟩

theorem located_iff {f : Point P → Prop} : Located f ↔
    ∀ p, ∃ q ≤ p, (∀ᶠ G in generic q, f G) ∨ ∀ᶠ G in generic q, ¬f G := by
  constructor
  · intro h p
    obtain ⟨q,l,x,e⟩ := h p
    by_cases k : x
    · exact ⟨q,l,.inl (e.mono fun _ y => y.mpr k)⟩
    exact ⟨q,l,.inr (e.mono fun _ y h => k (y.mp h))⟩
  intro h p
  obtain ⟨q,l,e|e⟩ := h p
  · exact ⟨q,l,True,e.mono fun _ y => eq_true y⟩
  exact ⟨q,l,False,e.mono fun _ y => eq_false y⟩

namespace Located
variable {f : Point P → X} {g : Point P → Y} {d : Point P → Prop}

theorem map (h : Located f) (k : X → Y) : Located (fun G => k (f G)) := by
  intro p
  obtain ⟨q,l,x,e⟩ := h p
  exact ⟨q,l,k x,e.mono fun _ y => congrArg k y⟩

theorem pair (h : Located f) (k : Located g) : Located (fun G => (f G,g G)) := by
  intro p
  obtain ⟨q,l,x,e⟩ := h p
  obtain ⟨r,i,y,j⟩ := k q
  exact ⟨r,i.trans l,(x,y),((e.filter_mono (generic_mono i)).and j).mono
    fun _ ⟨a,b⟩ => Prod.ext a b⟩

theorem neg (h : Located d) : Located (fun G => ¬d G) := h.map Not

theorem obtain (h : Located d) (e : ¬ ∀ᶠ G in generic p, d G) :
    ∃ q ≤ p, ∀ᶠ G in generic q, ¬d G := by
  by_contra! k
  apply e
  apply local_generic
  intro q l
  obtain ⟨r,i,w⟩ := located_iff.mp h q
  exact ⟨r,i,w.resolve_right (k r (i.trans l))⟩

theorem get (h : Located d) (e : ¬ ∀ᶠ G in generic p, ¬d G) :
    ∃ q ≤ p, ∀ᶠ G in generic q, d G := by
  obtain ⟨q,l,v⟩ := h.neg.obtain e
  exact ⟨q,l,v.mono fun _ k => not_not.mp k⟩

theorem reject (h : Located d) (n : ∀ q ≤ p, ¬∀ᶠ G in generic q, d G) :
    ∀ᶠ G in generic p, ¬d G := by
  by_contra e
  obtain ⟨q,l,v⟩ := h.get e
  exact n _ l v

theorem some {I : Type} [Countable I] {a : Point P → I → Prop}
    (h : ∀ i, Located (fun G => a G i)) : Located (fun G => ∃ i, a G i) := by
  apply located_iff.mpr
  intro p
  by_cases k : ∃ q ≤ p, ∃ i, ∀ᶠ G in generic q, a G i
  · obtain ⟨q,l,i,v⟩ := k
    exact ⟨q,l,.inl (v.mono fun _ y => ⟨i,y⟩)⟩
  have z (i : I) := (h i).reject (p := p) (fun q l y => k ⟨q,l,i,y⟩)
  exact ⟨p,le_rfl,.inr ((eventually_countable_forall.mpr z).mono fun _ y ⟨i,w⟩ => y i w)⟩

theorem all {I : Type} [Countable I] {a : Point P → I → Prop}
    (h : ∀ i, Located (fun G => a G i)) : Located (fun G => ∀ i, a G i) := by
  simpa using (some (a := fun G i => ¬ a G i) fun i => (h i).neg).neg

def name (h : Located f) : Mix.Name P X where
  val x := force fun G => f G = x
  single p x y s t := by
    obtain ⟨G,k,l⟩ := (Filter.Eventually.and s t).exists
    exact k.symm.trans l
  total := h

theorem named [Nonempty X] (h : Located f) (p : P) :
    ∀ᶠ G in generic p, read h.name G = f G := by
  apply local_generic
  intro q _
  obtain ⟨r,i,x,e⟩ := h q
  exact ⟨r,i,((read_at (n := h.name) (x := x) (p := r) e).and e).mono
    fun _ y => y.1.trans y.2.symm⟩

theorem pull (h : Located f) (π : Projection Q P) :
    Located (fun G => f (push π G)) := by
  intro q
  obtain ⟨p,l,x,e⟩ := h (π.proj q)
  obtain ⟨r,m,k⟩ := π.lift q p l
  exact ⟨r,m,x,(projection π r).eventually (e.filter_mono (generic_mono k))⟩

end Located

def pull (π : Projection Q P) (e : Event P X) : Event Q X :=
  let _ := cut_nonempty X
  fun n => ((located_read (e n)).pull π).name

theorem eval_pull (π : Projection Q P) (e : Event P X) (q : Q) :
    ∀ᶠ G in generic q, eval (pull π e) G = eval e (push π G) := by
  let _ := cut_nonempty X
  have l (n) := ((located_read (e n)).pull π).named q
  filter_upwards [eventually_countable_forall.mpr l] with G h
  unfold eval
  apply congrArg (Random.fromCuts (J := X))
  funext n
  exact h n

end
end PaperII.HighRandom
