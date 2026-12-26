import Moore.GroundSelector

/-!
Pairs of ground representatives along a descending prefix sequence.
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

variable (M : V.Picks R E) (b : Option L) (s : U) (l : X) (d e : Stage.Step X Z J)

def Possible (p : Cond _ R) :=
  (∃ w, Successor.Valid (V.frame w) d) ∧
  ∃ z, Good (H.language D) (Order.succ i) z ∧ Through (H.language D) i p.plan z ∧
    last (H.language D) i z = V.code d b

def Found (M : V.Picks R E) (b : Option L) (s : U) (l : X)
    (d e : Stage.Step X Z J) (p : Cond _ R) : Prop :=
  ∃ x y : Answer A L X Z J U,
    let r : Query X Z J := ⟨e,l,pattern x.localStep l⟩
    V.Accept E r p x ∧ Successor.Ext x.localStep d ∧
    H.value (Order.succ i) (x.recd.data (Order.succ i)).block ≤ H.value (Order.succ i) b ∧
    x.aux ≤ s ∧ y ∈ (M.all r).output p ∧ Common p x y

theorem obtain_pair (hd : Dense (H.language D) (Order.succ i) E)
    (ext : Successor.Ext d e) (p : Cond _ R) (h : V.Possible b d p) :
    ∃ q ≤ p, V.Found M b s l d e q := by
  obtain ⟨⟨w,valid⟩,z,hz,pz,zl⟩ := h
  have f := H.persistent D
  have ii := (Order.lt_succ i).le
  obtain ⟨u,hu,uz,up⟩ := reduction _ f ii hz p.good pz
  obtain ⟨r,t,hr,ru,ts,yes⟩ := hd u hu s
  obtain ⟨a,ha,ar,_⟩ := restrict _ f ii hr
  obtain ⟨v,rfl⟩ := R.cover ha
  have vp : v ≤ p := through_trans _ f ar (through_trans _ f (through_shrink _ ii ru) up)
  have rz := through_trans _ f ru uz
  have iq : InQuotient (H.language D) i {v.plan} r :=
    ⟨hr,admits_succ _ f ar (H.sat_self _ _)⟩
  have loc := local_last _ f iq
  have le := ext_last _ iq rz
  rw [zl] at le
  have le' : Ext (H.language D) i w (last (H.language D) i r) (V.code d b) :=
    ⟨le.1,le.2.1,le.2.2⟩
  obtain ⟨k,hk⟩ := V.decode loc d
  let x : Answer A L X Z J U := ⟨r,t,k⟩
  let j : Query X Z J := ⟨e,l,pattern k l⟩
  have ke := V.decoded_ext hk le' valid
  have aa : V.Accept E j v x := by
    refine ⟨hr,yes,ar,V.decoded_code loc hk rfl,ke.trans ext,rfl,?_⟩
    intro g mem
    have live : InQuotient (H.language D) i g r := ⟨hr,admits_succ _ f ar mem⟩
    exact V.decoded_valid (local_last _ f live) hk
  obtain ⟨q,qv,y,mem,com⟩ := M.find j v x aa
  exact ⟨q,qv.trans vp,x,y,Accept.down _ _ _ _ qv aa,ke,le.2.2,ts,mem,com⟩

theorem pair_along (hd : Dense (H.language D) (Order.succ i) E)
    (ext : Successor.Ext d e) (p : Cond _ R) :
    Along p fun G => Successor.Valid (V.frame (imageOf H R G)) d →
      V.Seen (imageOf H R G) d → (H.language D).allowed (Order.succ i) (imageOf H R G) b →
      ∃ q ∈ G, V.Found M b s l d e q := by
  apply (Along.respond (p := p) (V.Possible b d) (V.Found M b s l d e)
    (by
      rintro q r rq ⟨v,z,hz,l,h⟩
      exact ⟨v,z,hz,through_trans _ (H.persistent D) rq l,h⟩)
    (fun q _ => V.obtain_pair M b s l d e hd ext q)).mono
  intro G chain resp valid seen allowed
  have f := H.persistent D
  have pref := H.filter D (directed_image H R ⟨p,chain.mem⟩ chain.dir)
  obtain ⟨u,hu⟩ := pref.nonempty
  obtain ⟨z,hz,_,eq⟩ := realize _ f pref (V.code_valid valid seen b allowed) hu
  obtain ⟨_,⟨r,m,rfl⟩,l⟩ := hz.2
  exact resp ⟨r,m,⟨_,valid⟩,z,hz.1,(H.through D i _ _).mpr l,eq⟩

variable {m : X}
def restriction (d : Stage.Step X Z J) (m : X) := d.nodes.filter (· < m)

theorem all_pairs (hd : Dense (H.language D) (Order.succ i) E)
    (p : Cond _ R) (cnt : (P.body m).Countable) :
    Along p fun G => ∀ g : X → Finset Z, (∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ P.body m) →
      Successor.Valid (V.frame (imageOf H R G)) (trim d m g true) →
      V.Seen (imageOf H R G) (trim d m g true) →
      (H.language D).allowed (Order.succ i) (imageOf H R G) b →
      ∃ q ∈ G, V.Found M b s l (trim d m g true) (trim d m g false) q := by
  let N := restriction d m
  let T := ↥(Stage.FiniteParts (P.body m))
  let _ : Countable T := (Stage.parts_count cnt).to_subtype
  let restore (f : N → T) (x : X) := if h : x ∈ N then (f ⟨x,h⟩).val else ∅
  have a := Along.count fun f : N → T =>
    V.pair_along M b s l _ _ hd (trim_ext d m (restore f)) p
  apply a.mono
  intro G _ h g sub
  let f : N → T := fun x => ⟨g x.val,sub x.val (Finset.mem_filter.mp x.property).1
    (Finset.mem_filter.mp x.property).2⟩
  have eq (v : Bool) : trim d m g v = trim d m (restore f) v := by
    unfold trim
    congr 1
    funext x
    by_cases hx : x ∈ d.nodes ∧ x < m
    · have hn : x ∈ N := Finset.mem_filter.mpr hx
      simp [restore,hn,f]
    simp [hx]
  rw [eq true,eq false]
  exact h f

end
end Moore.Iteration.Chart
