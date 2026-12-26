import PaperII.CHSecondModel

/-! # A common lift on the full system of mixed names -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace ModelOf
variable {c : Mix.Coding T.system E} {M : ModelOf c} {G : Set P}
  {H : Set (Node T)} {a : Node T} {x : P × Option E}
open Tag (lvl pre pair name request task)

theorem initial (g : Generic M.inside G) (m : x ∈ M.names) (b : x.1 ∈ G) :
    ∃ a : Node T, a.base ∈ G ∧ a.data ∈ M.parts ∧ c.order.le (pack c a) x := by
  have nx : name x ∈ M.mem := m
  have e : decide c x ∈ M.demands :=
    M.closed [name x] (by simpa using nx) (Or.inr (mem_singleton _))
  obtain ⟨p,k,d⟩ := g.hits _ e (decide_dense c x)
  obtain ⟨q,_,u,v⟩ := g.directed _ k _ b
  have t := d.resolve_left (fun f => f ⟨q,u,v⟩)
  obtain ⟨a,y,eq,l⟩ := pickedOne pair (fun a : Node T => a.base = p ∧ c.order.le (pack c a) x) t
  have pm : pre p ∈ M.mem := g.sub k
  exact ⟨a,eq.symm ▸ k,(M.knows (M.closed [pre p,name x] (by simp [pm,nx]) y)).2,l⟩

def opened (M : ModelOf c) (H : Set (Node T)) :=
  {x ∈ M.names | ∃ a ∈ H, c.order.le (pack c a) x}

structure Extends (M : ModelOf c) (G : Set P) (x : P × Option E) (J : Set (P × Option E)) : Prop where
  sub : J ⊆ M.names
  start : x ∈ J
  directed : DirectedOn (fun x y => c.order.le y x) J
  up : ∀ u ∈ J, ∀ v ∈ M.names, c.order.le u v → v ∈ J
  hit : ∀ E ∈ M.asks, ∃ u ∈ J, u ∈ E
  proj : Prod.fst '' J = G

theorem opens (g : Generic M.inside G) (m : x ∈ M.names) (b : c.order.le (pack c a) x)
    (h : Lift M.inside G a H) : Extends M G x (M.opened H) := by
  let _ := c.order
  have kept (z) (k : z ∈ H) : pack c z ∈ M.opened H :=
    ⟨M.packed (M.sees (h.inside _ k)),z,k,le_rfl⟩
  refine ⟨fun _ e => e.1,⟨m,a,h.start,b⟩,?_,?_,?_,?_⟩
  · rintro y ⟨_,u,hu,eu⟩ z ⟨_,v,hv,ev⟩
    obtain ⟨w,l,s,t⟩ := h.directed _ hu _ hv
    exact ⟨pack c w,kept _ l,((pack_le c).mpr s).trans eu,((pack_le c).mpr t).trans ev⟩
  · rintro y ⟨_,u,hu,eu⟩ z f w
    exact ⟨f,u,hu,eu.trans w⟩
  · intro E f
    obtain ⟨n,rfl⟩ := mem_range.mp (M.listing.choose_spec ▸ f)
    obtain ⟨z,k,d⟩ := h.hit n
    obtain ⟨w,mw,ew,l⟩ := pickedOne name (fun y => y ∈ M.denseSet n ∧ pack c z ≤ y) d
    have zm := M.sees (h.inside _ k)
    have wm : name w ∈ M.mem :=
      M.closed [pair z,task (M.denseSet n)] (by simp [zm,(M.listed n).1]) mw
    exact ⟨w,⟨wm,z,k,l⟩,ew⟩
  · apply Subset.antisymm
    · rintro _ ⟨y,⟨e,u,k,l⟩,rfl⟩
      have ym : name y ∈ M.mem := e
      have yg : pre y.1 ∈ M.mem := M.closed [name y] (by simpa using ym) (mem_insert _ _)
      exact g.up u.base (h.proj ▸ (mem_image_of_mem Node.base k : u.base ∈ Node.base '' H))
        y.1 yg l.1
    · intro p k
      obtain ⟨y,d,rfl⟩ := show p ∈ Node.base '' H from h.proj.symm ▸ k
      exact ⟨_,kept _ d,rfl⟩


/-- For every generic of the first model, choose a single lift. Its
second-coordinate lower bound works simultaneously for every master
of the prefix satisfying B. -/
theorem complete (tot : Total P) (g : Generic M.inside G) (m : x ∈ M.names)
    (b : x.1 ∈ G) {B : P → Prop} (prescribe : T.SparseAt M.height B) :
    ∃ J, Extends M G x J ∧ ∃ a : Option E, ∀ r, (∀ p ∈ G, r ≤ p) → B r →
      ∀ y ∈ J, c.order.le (r,a) y := by
  obtain ⟨a,u,v,w⟩ := initial g m b
  obtain ⟨H,h,t,_,k⟩ := grow tot g M.blank (a := a) u v M.limit prescribe
  refine ⟨_,opens g m w h,Task.pure c t,?_⟩
  rintro r l y z ⟨_,f,p,s⟩
  obtain ⟨e,d⟩ := k r l y
  exact c.order.le_trans _ _ _ (Task.pair_le c e (d f p).1 (d f p).2) s
end ModelOf

end
end PaperII.CHSecond
