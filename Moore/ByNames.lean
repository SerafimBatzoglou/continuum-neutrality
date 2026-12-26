import Moore.Replies

/-!
A successor transfer using only names for countable sets of ground
objects. The ground part closes the model under two decision rules.
The prefix part extracts a witness whose compatibility is already a
statement about ground records.
-/
namespace Moore.Iteration
open Moore.Traces Set Ordinal Successor Skolem Skolem.Tag
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z J Y U : Type} [PartialOrder X] [OrderBot X]
  [Preorder Y] [Preorder U] {a b c : O} {hc : ω₁ < c} {K : Key}
  {F : Language A L W B} {i : O} {w : W} {P : Stage X Z J a b hc K}

variable {S : Set (Tag A L U)} {N : Elementary F (objects S) U}
  {ops : Operations F U} {D : DenseFamily A L U}

def PreparedFor (N : Elementary F (objects S) U) (ops : Operations F U)
    (i : O) (D : DenseFamily A L U) :=
  ∀ t, (∀ x ∈ t, x ∈ S) → ∀ n, (ops i D t n).Reflects N S

theorem prepared {G : Geometry F} {C : AntichainChoice U} (h : Standard G C S)
    (closed : Closed (Operations.rules ops) S) (mi : F.obj i ∈ objects S)
    (nd : dense D ∈ S) : PreparedFor h.elementary ops i D :=
  fun _ mem n => Operations.reflects ops h closed mi nd mem n

namespace View
variable (V : View F i w P Y)

theorem by_names (hF : Persistent F) (G : PrefixFilter F i w)
    {ground : Set (Set (Plan A L))} (gen : Meets F i w ground)
    (defined : GroundBelow F i ground D) (hd : Dense F (Order.succ i) D)
    (ih : Master F N i) (mi : F.obj i ∈ objects S)
    (known : ∀ p, plan p ∈ S → N.knows p)
    (factorKnown : ∀ u, factor u ∈ S → N.knowsU u)
    (names : PreparedFor N ops i D)
    (cuts : Game.Cuts a b c) (sel : Selector P.frame (V.projected D))
    (out : ∀ t : List (Tag A L U),
      V.answers D cuts sel {x | x ∈ t} ⊆ Operations.active ops i w D t)
    (nil : P.body ⊥ = ∅) (inj : V.Distinct)
    (lad : ∀ m, m ≠ ⊥ → Game.Cuts.Ladders a b (P.node m) P.label)
    {q : Plan A L} (hq : InQuotient F i w q) (mq : Contains F (objects S) (Order.succ i) q)
    (s : U) :
    ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F (Order.succ i) r ∧ D r t ∧
      Compatible F (Order.succ i) q r ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  obtain ⟨p,hp,hpq,_⟩ := in_prefix F hF hq
  have mp : Contains F (objects S) i p :=
    contains_mono F hpq (fun k hk => mq k (hk.trans (Order.lt_succ i).le))
  have belongs : Operations.Internal ops S i w D := by
    rintro t mem x ⟨n,r,hr,e⟩
    obtain ⟨v,hv,vp,vr⟩ := G.directed _ _ hp hr
    exact (ops i D t n).inside (names t mem n) ih s hv.1 (contains_mono F vp mp)
      ((ops i D t n).down r v x hv.1 vr e)
  obtain ⟨d,y,hd',eq⟩ := V.represents (local_last F hF hq)
  obtain ⟨m,em,hm⟩ := V.master_entry mi mq hd' eq
  have closed := V.closed_model D cuts sel hm.actual em
    (V.closes D cuts sel belongs out) N.model nil inj
  obtain ⟨v,u,hu,⟨r,nr,nt,hr,er,dr⟩,⟨z,hz,hzu⟩,f,hf,hfd,hfv⟩ :=
    closed.master hm (lad m hm.actual)
      (V.dense_pairs hF G gen defined hd) (y,s)
  have eq' : Ext F i w (V.code f z.1) (last F i q) := by
    rw [← eq]; exact V.code_ext hfd hz.1
  have er' : Ext F i w (V.code f z.1) (last F i r) := by
    rw [← er]; exact V.code_ext hfv hzu.1
  obtain ⟨k,hk,hkq,hkr⟩ := lift_compat F hF G hq hr (V.code_valid hf z.1) eq' er'
  exact ⟨r,u.2,known _ nr,factorKnown _ nt,hr.1,dr,⟨k,hk.1,hkq,hkr⟩,z.2,hz.2,hzu.2⟩

end View
end
end Moore.Iteration
