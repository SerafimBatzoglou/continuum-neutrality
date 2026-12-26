import Moore.ChartHull

/-!
Lift a matched pair to a common ground condition. The common block
and protected region can be certified at different filter members.
-/
namespace Moore.Iteration.Chart
open Traces Set Ordinal Reading Successor Skolem Skolem.Tag
open Game.Forced (Along ChainAt)
open scoped Classical
noncomputable section
universe u v z
variable {A : Type u} {L : Type v} {B : Type z} [PartialOrder B] [OrderTop B]
  {X Z J U : Type} [PartialOrder X] [OrderBot X] [Preorder U]
  {a b c : O} {hc : ω₁ < c} {K : Key} {P : Stage X Z J a b hc K}
  {H : Skeleton A L B} {D : O → Signals A L} {i : O}
  {R : Presentation (H.language D) i}
  (V : Chart (H.language D) i P)
  {E : DenseFamily A L U}

variable {d : Stage.Step X Z J} {m l : X} {b : Option L} {g : X → Finset Z}
  {p : Cond _ R} {D₀ : Set (Cond _ R)} {q : Plan A L}
  {M : V.Picks R E} {s : U}

theorem at_member (chain : ChainAt p D₀) :
    PrefixFilter (H.language D) i (imageOf H R D₀) :=
  H.filter D (directed_image H R ⟨p,chain.mem⟩ chain.dir)

omit [Preorder U] in
theorem locates {x : Answer A L X Z J U} {r : Query X Z J}
    (h : V.Accept E r p x) (hp : p ∈ D₀) :
    InQuotient (H.language D) i (imageOf H R D₀) x.recd ∧
      Successor.Valid (V.frame (imageOf H R D₀)) x.localStep ∧
      V.Seen (imageOf H R D₀) x.localStep := by
  have a : (H.language D).admits (Order.succ i) (imageOf H R D₀) p.plan :=
    ⟨p.plan,mem_image_of_mem _ hp,H.refl _ _⟩
  have ok : InQuotient (H.language D) i (imageOf H R D₀) x.recd :=
    ⟨h.1,admits_succ _ (H.persistent D) h.2.2.1 a⟩
  exact ⟨ok,h.2.2.2.2.2.2 _ a,V.seen_ns (local_last _ (H.persistent D) ok)
    (congrArg Slice.nodes h.2.2.2.1)⟩

theorem matched (chain : ChainAt p D₀)
    (iq : InQuotient (H.language D) i (imageOf H R D₀) q)
    (eq : V.code d b = last (H.language D) i q)
    (h : Successor.Master (V.frame (imageOf H R D₀)) d m)
    (lastNode : ∀ z ∈ d.nodes, z < m → z ≤ l)
    {zone : X → Prop} (shield : Shields (V.frame (imageOf H R D₀)) d m zone g)
    {r : Cond _ R} (hr : r ∈ D₀)
    (found : V.Found M b s l (trim d m g true) (trim d m g false) r)
    {S : Set (Tag A L U)}
    (closed : ∀ j : Query X Z J, j.last = l → (j.pat : Set X) ⊆ Iio l →
      j.bare = trim d m g false → ∀ y ∈ (M.all j).output r,
        plan y.recd ∈ S ∧ factor y.aux ∈ S ∧
          Successor.Inside (V.frame (imageOf H R D₀)) m zone y.localStep) :
    ∃ u t, plan u ∈ S ∧ factor t ∈ S ∧ Good (H.language D) (Order.succ i) u ∧ E u t ∧
      Compatible (H.language D) (Order.succ i) q u ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  obtain ⟨x,y,ax,xd,xb,xs,my,z,u,hz,zx,zy,ux,uy⟩ := found
  let j : Query X Z J := ⟨trim d m g false,l,pattern x.localStep l⟩
  obtain ⟨nr,nt,ins⟩ := closed j rfl (fun _ m => (Finset.mem_filter.mp m).2) rfl _ my
  have ay := M.good j r _ my
  obtain ⟨_,vx,_⟩ := V.locates ax hr
  obtain ⟨iy,vy,sy⟩ := V.locates ay hr
  obtain ⟨valid,ed,ey⟩ := amalgamate h shield vx xd vy ay.2.2.2.2.1 ins lastNode ay.2.2.2.2.2.1
  have f := H.persistent D
  have seen : V.Seen (imageOf H R D₀) (joinAt d y.localStep m) := by
    have sd := V.seen_ns (local_last _ f iq) (d := d) (congrArg Slice.nodes eq)
    exact fun x hx n => (Finset.mem_union.mp hx).elim (fun e => sd _ e n) (fun e => sy _ e n)
  have az : (H.language D).allowed (Order.succ i) (imageOf H R D₀) z :=
    Or.inr ⟨r.plan,⟨r.plan,mem_image_of_mem _ hr,H.refl _ _⟩,hz⟩
  have a := V.code_valid valid seen z az
  have e1 : Ext (H.language D) i (imageOf H R D₀) (V.code (joinAt d y.localStep m) z)
      (last (H.language D) i q) := by
    rw [← eq]
    exact V.code_ext ed (zx.trans xb)
  have e2 : Ext (H.language D) i (imageOf H R D₀) (V.code (joinAt d y.localStep m) z)
      (last (H.language D) i y.recd) := by
    rw [← ay.2.2.2.1]
    exact V.code_ext ey zy
  obtain ⟨v,iv,vq,vr⟩ := lift_compat _ f (at_member chain) iq iy a e1 e2
  exact ⟨y.recd,y.aux,nr,nt,iy.1,ay.2.1,⟨v,iv.1,vq,vr⟩,u,ux.trans xs,uy⟩

end
end Moore.Iteration.Chart
