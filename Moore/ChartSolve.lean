import Moore.ChartCollect
import Moore.ChartMatch
import Moore.ChartShields
import Moore.RelativeGround

/-!
# The successor master implication in the ground universe

The directed sequence meets only countably many requirements. In
particular the earlier cardinal bounds are used on the ground poset.
No filter generic over the universe is assumed to belong to it.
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

open Stage (FiniteParts parts_count Bare)
variable (M : V.Picks R E) (G : Geometry (H.language D)) (C : AntichainChoice U)
    (cov : Relative.Cover (Cond _ R)) (setup : V.Setup R)
    (cuts : Game.Cuts a b c) (S : Set (Tag A L U))

def Ready : Prop :=
  ∀ N ∈ FiniteParts (V.lower S), ∀ B₀ ∈ FiniteParts (V.decor S),
    (∀ p : Cond _ R, InternalAt G C S p →
      Along p (Safe cuts (V.collect M G cov setup.nil N B₀) (points c S (H.language D)))) ∧
    (∀ p : Cond _ R, InternalAt G C S p → (V.reports M G cov N B₀).output p ⊆ S)

variable [Nonempty U]

theorem ready (base : Relative.Base G i) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond _ R)) (sm : κ ≤ Order.cof a.ToType) :
    Often (V.Ready M G C cov setup cuts) := by
  obtain ⟨d,g,h⟩ := base
  apply V.supports G
  intro N B₀
  exact (ground_guard cuts G C (V.collect M G cov setup.nil N B₀) h cc sm).and
    ((V.reports M G cov N B₀).often G C)

variable {S G C M cov setup cuts V} {p : Cond _ R}
    {q : Plan A L} {m : X} {d : Stage.Step X Z J}

omit [Nonempty U] [OrderBot X] in
theorem bare_trim (g : X → Finset Z) {T : Set Z}
    (dec : ∀ x ∈ d.nodes, x < m → ↑(d.dec x) ⊆ T)
    (guard : ∀ x ∈ d.nodes, x < m → ↑(g x) ⊆ T) :
    Bare (restriction d m) T (trim d m g false) := by
  refine ⟨rfl,by simp [trim],?_,?_⟩
  · intro x hx
    have no : ¬(x ∈ d.nodes ∧ x < m) := fun h => hx (Finset.mem_filter.mpr h)
    simp [trim,no]
  intro x hx
  obtain ⟨hd,lt⟩ := Finset.mem_filter.mp hx
  simpa [trim,hd,lt] using And.intro (dec x hd lt) (guard x hd lt)

omit [Nonempty U] in
theorem Ready.solve (u : V.Ready M G C cov setup cuts S)
    (std : Standard G C S) (ip : InternalAt G C S p)
    (hq : Good (H.language D) (Order.succ i) q) (pq : Through (H.language D) i p.plan q)
    (hd : Dense (H.language D) (Order.succ i) E) (s : U)
    (he : V.code d (q.data (Order.succ i)).block = last (H.language D) i q)
    (valid : ∀ w, (H.language D).admits (Order.succ i) w p.plan →
      Successor.Valid (V.frame w) d)
    (nm : m ≠ ⊥) (hm : m ∈ d.nodes)
    (em : V.node m = H.proj (objects S) (Order.succ i)) :
    ∃ r t, plan r ∈ S ∧ factor t ∈ S ∧ Good (H.language D) (Order.succ i) r ∧ E r t ∧
      Compatible (H.language D) (Order.succ i) q r ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  have vp := valid _ (H.sat_self _ _)
  obtain ⟨l,hl,lt,latest⟩ := preceding vp nm
  let N := restriction d m
  have eZ := (V.traces nm em).2
  have eX := V.exact_lower G std nm em
  have n : N ∈ FiniteParts (V.lower S) := fun x hx =>
    (V.traces nm em).1 (Finset.mem_filter.mp hx).2
  have small : (P.body m).Countable := eZ ▸ V.count_decor std.count
  have all : Along p fun g => ∀ B' ∈ FiniteParts (P.body m),
      Safe cuts (V.collect M G cov setup.nil N B') (P.node m) g := by
    apply Along.each (parts_count small)
    intro B' sub
    rw [V.node_marks setup nm em]
    exact (u N n B' (by rw [eZ];exact sub)).1 p ip
  let b' := (q.data (Order.succ i)).block
  have pairs := V.all_pairs M b' s l d hd p small
  obtain ⟨D₀,chain,⟨a,pick⟩,safe⟩ :=
    (((setup.along_shields cuts p d).and pairs).and all).exists_chain
  let w := imageOf H R D₀
  have mem : (H.language D).admits (Order.succ i) w p.plan :=
    ⟨p.plan,mem_image_of_mem _ chain.mem,H.refl _ _⟩
  have iq : InQuotient (H.language D) i w q :=
    ⟨hq,admits_succ _ (H.persistent D) pq mem⟩
  have loc := local_last _ (H.persistent D) iq
  have master : Successor.Master (V.frame w) d m := ⟨valid _ mem,hm,nm⟩
  obtain ⟨B₀,sub,dec,provide⟩ := a m master
  obtain ⟨v,hv,t,tm,g,restr,shield⟩ := provide _ (safe B₀ sub)
  let Y := B₀ ∪ t.image P.stamp
  have ye : (↑Y : Set Z) = (↑B₀ : Set Z) ∪ P.stamp '' (↑t : Set c.ToType) := by simp [Y]
  have ym : ↑Y ⊆ P.body m := by
    rw [ye]
    exact union_subset sub (image_subset_iff.mpr (fun j hj => (P.proj _ _).mp (tm hj)))
  have gm (x) (hx : x ∈ d.nodes) (xm : x < m) : ↑(g x) ⊆ P.body m :=
    (restr x hx xm).trans (ye ▸ ym)
  have seen := V.seen_ns (d := d) loc (congrArg Slice.nodes he)
  obtain ⟨r,hr,found⟩ := pick g gm (trim_valid master (shield v le_rfl) true)
    (fun _ h ne => seen _ (Finset.mem_filter.mp h).1 ne) loc.checks.1
  obtain ⟨z,hz,zv,zr⟩ := chain.dir _ hv _ hr
  have nz := InternalAt.down G C ip (chain.le _ hz)
  apply V.matched chain iq he master latest (shield z zv) hr found
  intro j eq pat jb y my
  have jl : j.last ∈ N := eq.symm ▸ Finset.mem_filter.mpr ⟨hl,lt⟩
  have jp : (j.pat : Set X) ⊆ Iio j.last := by rw [eq];exact pat
  have bare : Bare N (↑Y : Set Z) j.bare := by
    rw [ye,jb]
    exact bare_trim g (fun x hx xm => (dec x hx xm).trans subset_union_left) restr
  have zy := (M.all j).down (show z ≤ r from zr) my
  have small' := (u N n Y (by rw [eZ];exact ym)).2 z nz
  obtain ⟨nr,nt,tags⟩ := V.report_tags ((V.reports_mem M G cov N Y jl jp bare zy).trans small')
  refine ⟨nr,nt,?_,?_,?_⟩
  · intro x hx
    change x ∈ Iio m
    rw [← eX]
    exact Or.inr (tags x hx).1
  · exact V.collect_mem M G cov setup.nil N B₀ jl jp (ye ▸ bare) zy
  intro x hx
  change ↑(y.localStep.dec x) ⊆ P.body m
  rw [← eZ]
  exact fun _ t => (tags x hx).2 _ t

omit [Nonempty U] in
theorem Ready.one (u : V.Ready M G C cov setup cuts S)
    (std : Standard G C S) (mi : H.obj i ∈ objects S)
    (master : Iteration.Master (H.language D) std.elementary i)
    (hq : Good (H.language D) (Order.succ i) q)
    (mq : Contains (H.language D) (objects S) (Order.succ i) q)
    (hd : Dense (H.language D) (Order.succ i) E) (s : U) :
    ∃ r t, plan r ∈ S ∧ factor t ∈ S ∧ Good (H.language D) (Order.succ i) r ∧ E r t ∧
      Compatible (H.language D) (Order.succ i) q r ∧ ∃ z, z ≤ s ∧ z ≤ t := by
  have f := H.persistent D
  obtain ⟨u₀,hu,uq,_⟩ := restrict _ f (Order.lt_succ i).le hq
  obtain ⟨p,rfl⟩ := R.cover hu
  have ip : InternalAt G C S p :=
    ⟨⟨std,master⟩,contains_mono _ uq (fun k le => mq k (le.trans (Order.le_succ i)))⟩
  have iq : InQuotient (H.language D) i {p.plan} q :=
    ⟨hq,admits_succ _ f uq (H.sat_self _ _)⟩
  have loc := local_last _ f iq
  obtain ⟨d,dd⟩ := V.decode loc ⟨∅,fun _ => ∅,fun _ => ∅⟩
  have eq := V.decoded_code loc dd rfl
  have mon : H.proj (objects S) (Order.succ i) ∈ V.ns d := by
    rw [show V.ns d = (last (H.language D) i q).nodes from congrArg Slice.nodes eq]
    exact mq _ le_rfl (H.active_succ mi)
  obtain ⟨m,hm,nm,em⟩ := mon
  refine u.solve std ip hq uq hd s eq ?_ nm hm em
  intro w mem
  have ok : InQuotient (H.language D) i w q := ⟨hq,admits_succ _ f uq mem⟩
  exact V.decoded_valid (local_last _ f ok) dd

theorem next_step (V : Chart (H.language D) i P)
    (G : Geometry (H.language D)) (C : AntichainChoice U)
    (setup : V.Setup R) (cuts : Game.Cuts a b c)
    (base : Relative.Base G i) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond _ R)) (sm : κ ≤ Order.cof a.ToType)
    (select : ∀ E : DenseFamily A L U, Nonempty (V.Picks R E)) :
    Relative.Next G C i := by
  let pick := fun E => Classical.choice (select E)
  let cov := Relative.cover R base.rich
  have aa := fun E => V.ready (pick E) G C cov setup cuts base cc sm
  let names (s : Set (Tag A L U)) := Tag.dense ⁻¹' s
  have cnt : ∀ s, s.Countable → (names s).Countable :=
    fun _ h => h.preimage (fun _ _ eq => Tag.dense.inj eq)
  have a := Often.finite names cnt (fun _ E m =>
    ⟨{dense E},singleton_subset_iff.mpr m,finite_singleton _,rfl⟩) aa
  apply a.mono
  intro S cl std mi master q hq mq E mem hd s
  exact (cl E mem).one std mi master hq mq hd s

end
end Moore.Iteration.Chart
