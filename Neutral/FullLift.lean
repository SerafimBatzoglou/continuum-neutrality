import Neutral.StepModel
/-! Transfer the lift from the dense presentation to all two-step
names in the first model, with equality of projections and the
same quotient lower bound for every permissible tower master. -/
namespace Neutral.ListStep.Prefix.ModelOf
open Moore Moore.Reading Moore.Iteration.Skolem Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P} {M : ModelOf N} {G : Set P}
  {H : Set (Pair N)} {a : Pair N} {x : Full N}
open Item (lvl pre pair name request task)

theorem initial (g : Generic M.inside G) (m : x ∈ M.names) (b : x.base ∈ G) :
    ∃ a : Pair N, a.base ∈ G ∧ a.data ∈ M.parts ∧ pack a ≤ x := by
  have nx : name x ∈ M.mem := m
  have e : decideName x ∈ M.demands :=
    M.closed [name x] (by simpa using nx) (Or.inr (mem_singleton _))
  obtain ⟨p,k,d⟩ := g.hits _ e (dense_decide x)
  obtain ⟨q,_,u,v⟩ := g.directed _ k _ b
  have t := d.resolve_left (fun f => f ⟨q,u,v⟩)
  obtain ⟨a,y,eq,l⟩ := pickedOne pair (fun a : Pair N => a.base = p ∧ pack a ≤ x) t
  have pm : pre p ∈ M.mem := g.sub k
  exact ⟨a,eq.symm ▸ k,(M.knows (M.closed [pre p,name x] (by simp [pm,nx]) y)).2,l⟩

def opened (M : ModelOf N) (H : Set (Pair N)) :=
  {x ∈ M.names | ∃ a ∈ H, pack a ≤ x}

structure Extends (M : ModelOf N) (G : Set P) (x : Full N) (J : Set (Full N)) : Prop where
  sub : J ⊆ M.names
  start : x ∈ J
  directed : DirectedOn (· ≥ ·) J
  up : ∀ u ∈ J, ∀ v ∈ M.names, u ≤ v → v ∈ J
  hit : ∀ E ∈ M.asks, ∃ u ∈ J, u ∈ E
  proj : Full.base '' J = G

theorem opens (g : Generic M.inside G) (m : x ∈ M.names) (b : pack a ≤ x)
    (h : Lift M.inside G a H) : Extends M G x (M.opened H) := by
  have kept (z) (k : z ∈ H) : pack z ∈ M.opened H :=
    ⟨M.packed (M.sees (h.inside _ k)),z,k,le_rfl⟩
  refine ⟨fun _ e => e.1,⟨m,a,h.start,b⟩,?_,?_,?_,?_⟩
  · rintro y ⟨_,u,hu,eu⟩ z ⟨_,v,hv,ev⟩
    obtain ⟨w,l,s,t⟩ := h.directed _ hu _ hv
    exact ⟨pack w,kept _ l,(pack_le.mpr s).trans eu,(pack_le.mpr t).trans ev⟩
  · rintro y ⟨_,u,hu,eu⟩ z f w
    exact ⟨f,u,hu,eu.trans w⟩
  · intro E f
    obtain ⟨n,rfl⟩ := mem_range.mp (M.listing.choose_spec ▸ f)
    obtain ⟨z,k,d⟩ := h.hit n
    obtain ⟨w,mw,ew,l⟩ := pickedOne name (fun y => y ∈ M.E n ∧ pack z ≤ y) d
    have zm := M.sees (h.inside _ k)
    have wm : name w ∈ M.mem :=
      M.closed [pair z,task (M.E n)] (by simp [zm,(M.listed n).1]) mw
    exact ⟨w,⟨wm,z,k,l⟩,ew⟩
  · apply Subset.antisymm
    · rintro _ ⟨y,⟨e,u,k,l⟩,rfl⟩
      have ym : name y ∈ M.mem := e
      have yg : pre y.base ∈ M.mem := M.closed [name y] (by simpa using ym) (mem_insert _ _)
      exact g.up u.base (h.proj ▸ (mem_image_of_mem Pair.base k : u.base ∈ Pair.base '' H))
        y.base yg l.1
    · intro p k
      obtain ⟨y,d,rfl⟩ := show p ∈ Pair.base '' H from h.proj.symm ▸ k
      exact ⟨_,kept _ d,rfl⟩

def BelowAll (r : P) (t : Part) (J : Set (Full N)) : Prop :=
  ∃ m : Allows N r t, ∀ y ∈ J, pack (N := N) ⟨r,t,m⟩ ≤ y

theorem complete (tot : TotalProper P) (g : Generic M.inside G) (m : x ∈ M.names)
    (b : x.base ∈ G) (S : ModelOf N) :
    Dense (Decides N M.height) ∧
    ∃ J, Extends M G x J ∧ ∃ t : Part, t.top = M.height ∧
      ∀ r, (∀ p ∈ G, r ≤ p) → Master r S.bases (Decides N M.height) → BelowAll r t J := by
  obtain ⟨a,u,v,w⟩ := initial g m b
  obtain ⟨C,law⟩ := ladder_exists
  obtain ⟨d,H,h,t,l,k⟩ := omega_complete tot.total g M.blank (a := a) u v M.limit
    (points C law M.limit) S.bases S.small
  refine ⟨d,_,opens g m w h,t,l,fun r low mas => ?_⟩
  obtain ⟨e,z⟩ := k r low mas
  refine ⟨e,?_⟩
  rintro y ⟨_,f,p,s⟩
  exact (pack_le.mpr (z _ p)).trans s

/-- ALM tower genericity on the prefix, with only the tower information
used in the proof retained. -/
def TowerGeneric (M : ℕ → ModelOf N) (r : P) :=
  ∀ i, ∀ D ∈ (M i).demands, Dense D → Master r (M i).bases D

def OmegaComplete (N : Input P) :=
  ∀ M : ℕ → ModelOf N, lvl (M 0).height ∈ (M 1).mem →
  ∀ G, Generic (M 0).inside G → ∀ x ∈ (M 0).names, x.base ∈ G →
    ∃ J, Extends (M 0) G x J ∧
      ∀ r, (∀ p ∈ G, r ≤ p) → TowerGeneric M r → ∃ t, BelowAll r t J

theorem alm_complete (tot : TotalProper P) (N : Input P) : OmegaComplete N := by
  intro M e G g x m b
  obtain ⟨d,J,h,t,_,k⟩ := complete tot g m b (M 1)
  have f : Decides N (M 0).height ∈ (M 1).demands :=
    (M 1).closed [lvl (M 0).height,lvl (M 0).height] (by simp [e]) (mem_singleton _)
  exact ⟨J,h,fun r l u => ⟨t,k r l (u 1 _ f d)⟩⟩

end
end Neutral.ListStep.Prefix.ModelOf
