import Neutral.CHLetters
/-! Transfer ω-completeness to the coded two-step presentation.
The first model needs only closure under the name map, representatives,
and images and fibers of the dense sets it knows. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]
namespace Global
open ModelOf
variable {N : Input P}

structure Trace (M : ModelOf N) where
  known : Set (P × Letter)
  asks : Set (Set (P × Letter))
  image : ∀ x ∈ known, display N x ∈ M.names
  rep : ∀ y ∈ M.names, ∃ a, (y.base,a) ∈ known ∧
    display N (y.base,a) ≤ y ∧ y ≤ display N (y.base,a)
  dense : ∀ D ∈ asks, @Dense _ (order N) D
  close : ∀ D ∈ asks, Item.task (display N '' D) ∈ M.mem
  sectionOf : ∀ D ∈ asks, ∀ y ∈ M.names, y ∈ display N '' D →
    ∃ x ∈ known, x ∈ D ∧ display N x = y

structure Lifts {M : ModelOf N} (A : Trace M) (G : Set P)
    (x : P × Letter) (J : Set (P × Letter)) : Prop where
  sub : J ⊆ A.known
  start : x ∈ J
  directed : DirectedOn (fun u v => (order N).le v u) J
  up : ∀ u ∈ J, ∀ v ∈ A.known, (order N).le u v → v ∈ J
  hit : ∀ D ∈ A.asks, ∃ u ∈ J, u ∈ D
  proj : Prod.fst '' J = G

def CodedComplete (N : Input P) : Prop :=
  ∀ M : ℕ → ModelOf N, Item.lvl (M 0).height ∈ (M 1).mem →
  ∀ (A : Trace (M 0)) G, Generic (M 0).inside G → ∀ x ∈ A.known, x.1 ∈ G →
    ∃ J, Lifts A G x J ∧ ∀ r, (∀ p ∈ G, r ≤ p) → TowerGeneric M r →
      ∃ a, ∀ y ∈ J, (order N).le (r,a) y

theorem coded (en : #(Global N) ≤ two) (t : TotalProper P) : CodedComplete N := by
  intro M f A G g x m b
  obtain ⟨J,h,z⟩ := alm_complete t N M f G g _ (A.image _ m) b
  let K := {y ∈ A.known | display N y ∈ J}
  have rep (w) (d : w ∈ J) : ∃ a, (w.base,a) ∈ K ∧ display N (w.base,a) ≤ w := by
    obtain ⟨a,s,u,v⟩ := A.rep w (h.sub d)
    exact ⟨_,⟨s,h.up _ d _ (A.image _ s) v⟩,u⟩
  refine ⟨K,⟨fun _ h => h.1,⟨m,h.start⟩,?_,?_,?_,?_⟩,?_⟩
  · intro y u w v
    obtain ⟨b,s,i,j⟩ := h.directed _ u.2 _ v.2
    obtain ⟨a,k,l⟩ := rep b s
    exact ⟨_,k,l.trans i,l.trans j⟩
  · exact fun y u w v l => ⟨v,h.up _ u.2 _ (A.image _ v) l⟩
  · intro D d
    have dense : Dense (display N '' D) := by
      intro w
      obtain ⟨a,k,_⟩ := cover en w
      obtain ⟨u,l,s⟩ := A.dense D d (w.base,a)
      exact ⟨_,(show display N u ≤ display N (w.base,a) from l).trans k,mem_image_of_mem _ s⟩
    obtain ⟨w,u,v⟩ := h.hit _ ⟨A.close D d,dense⟩
    obtain ⟨y,s,r,rfl⟩ := A.sectionOf D d _ (h.sub u) v
    exact ⟨_,⟨s,u⟩,r⟩
  · rw [← h.proj]
    apply Subset.antisymm
    · rintro _ ⟨y,u,rfl⟩
      exact ⟨_,u.2,rfl⟩
    rintro _ ⟨y,u,rfl⟩
    obtain ⟨_,k,_⟩ := rep y u
    exact ⟨_,k,rfl⟩
  intro r l q
  obtain ⟨s,u,v⟩ := z r l q
  obtain ⟨a,k,_⟩ := cover en (pack (N := N) ⟨r,s,u⟩)
  exact ⟨a,fun y e => k.trans (v _ e.2)⟩

end Global
end
end Neutral.CH
