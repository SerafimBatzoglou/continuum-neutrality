import Neutral.Press

/-! The fragment of elementarity used for a suitable first model.
Requests are parameterized by finite patterns of words. No common
extension of G or lift of G occurs in the model hypotheses. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P} {δ : I}

def Knows (A : Set P) (B : Set Part) (a : Pair N) := a.base ∈ A ∧ a.data ∈ B

structure Inside (N : Input P) (δ : I) where
  bases : Set P
  small : bases.Countable
  parts : Set Part
  low : ∀ t ∈ parts, t.top < δ
  demands : Set (Set P)
  dense : ℕ → Set (Pair N)
  asks : ∀ n, Dense (dense n)
  request : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ,
    {p | demand a β (dense n) p} ∈ demands
  bound : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ, ∀ p ∈ bases,
    (∃ ν, Bounded a β (dense n) p ν) → ∃ ν < δ, Bounded a β (dense n) p ν
  witness : ∀ a, Knows bases parts a → ∀ n, ∀ β < δ, ∀ p ∈ bases,
    ∀ ν < δ, ∀ u : Pattern, (∀ x ∈ u, x.1 < ν) →
      (∃ b, Goal a β (dense n) u b ∧ p ≤ b.base ∧ b.data.top < ν) →
      ∃ b, Knows bases parts b ∧ Goal a β (dense n) u b ∧ p ≤ b.base ∧ b.data.top < ν

structure Generic (M : Inside N δ) (G : Set P) : Prop where
  sub : G ⊆ M.bases
  directed : DirectedOn (· ≥ ·) G
  up : ∀ p ∈ G, ∀ q ∈ M.bases, p ≤ q → q ∈ G
  hits : ∀ D ∈ M.demands, Dense D → ∃ p ∈ G, p ∈ D

variable {M : Inside N δ} {G : Set P} {D : Set I} {w : Writer}

def Honors (D : Set I) (w : Writer) (s : Part) : Prop :=
  ∀ i ∈ D, i < s.top → s.words i = w i

def Live (M : Inside N δ) (G : Set P) (D : Set I) (w : Writer) (a : Pair N) :=
  a.base ∈ G ∧ a.data ∈ M.parts ∧ Honors D w a.data

theorem graph (F : Set I) (fin : F.Finite) (w : Writer) :
    ∃ u : Pattern, Prod.fst '' (u : Set (I × Piece)) = F ∧ ∀ i ∈ F, letter u i = w i := by
  let u := fin.toFinset.image (fun i => (i,w i))
  refine ⟨u,?_,?_⟩
  · ext i
    simp [u,Set.mem_image]
  intro i m
  have x : ∃ y, (i,y) ∈ u := ⟨w i,Finset.mem_image_of_mem _ (fin.mem_toFinset.mpr m)⟩
  rw [letter,dite_eq_left x]
  obtain ⟨j,_,e⟩ := Finset.mem_image.mp x.choose_spec
  have a : j = i := (Prod.mk.inj e).1
  exact (Prod.mk.inj e).2.symm.trans (congrArg w a)

theorem advance (tot : Total P) (g : Generic M G) (sp : Sparse δ D)
    {a : Pair N} (o : Live M G D w a) (n : ℕ) {β : I} (lt : β < δ) {p : P} (hg : p ∈ G) :
    ∃ b ≤ a, Live M G D w b ∧ b ∈ M.dense n ∧ β < b.data.top ∧ b.base ≤ p := by
  obtain ⟨t,m,l,k⟩ := g.directed _ o.1 p hg
  let y : Pair N := ⟨t,a.data,lower N a.yes l⟩
  have hy : Knows M.bases M.parts y := ⟨g.sub m,o.2.1⟩
  obtain ⟨v,hv,pass⟩ := g.hits _ (M.request y hy n β lt) (demand_dense y β _ tot (M.asks n))
  obtain ⟨s,_,sv,st⟩ := g.directed v hv t m
  obtain ⟨ν,low,_,bound⟩ := M.bound y hy n β lt v (g.sub hv)
    (pass.resolve_left (fun bad => bad ⟨s,sv,st⟩))
  let F := D ∩ Iio ν
  have f : F.Finite := (sp.2 _ low).subset fun _ i => ⟨i.1,(mem_Iio.mp i.2).le⟩
  obtain ⟨u,e,r⟩ := graph F f w
  have pu : ∀ x ∈ u, x.1 < ν := by
    intro x a
    have : x.1 ∈ F := e ▸ mem_image_of_mem Prod.fst (show x ∈ (u : Set _) from a)
    exact this.2
  obtain ⟨b,mb,⟨by',inD,high,ok⟩,vb,hb⟩ :=
    M.witness y hy n β lt v (g.sub hv) ν low u pu (bound u pu)
  have le : b ≤ a := ⟨by'.1.trans l,by'.2⟩
  refine ⟨b,le,⟨g.up v hv _ mb.1 vb,mb.2,?_⟩,inD,high,by'.1.trans k⟩
  intro i hi ib
  rcases lt_or_ge i a.data.top with il|il
  · exact (le.2.2 _ il).trans (o.2.2 _ hi il)
  have m : i ∈ F := ⟨hi,ib.trans hb⟩
  exact (ok i (e.symm ▸ m) il).2.trans (r i m)

end
end Neutral.ListStep.Prefix
