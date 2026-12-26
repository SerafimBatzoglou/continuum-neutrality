import PaperII.HighSecondPacket

/-! # One selector for the current letter and every unused product

Apply the relative Δ-system lemma to the current finite supports.
Thin to one choice of signs on the root and combine that root with
the still unused auxiliary diagram. The guarded master bound for
this single fixed product suffices.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Traces Set
open Moore.Relative (Big live)
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z : Type} {F : Language A L W B}
  {i : O} {R : Presentation F i} {D : Record F X Z}
  {clock : X → O} {b : Finset (X × Bool)} {link : Z → Z → Prop}

def Late (clock : X → O) (i : O) (b : Finset (X × Bool)) :=
  ∀ a ∈ b, i ≤ clock a.1

def Unused (D : Record F X Z) (link : Z → Z → Prop) (clock : X → O)
    (R : Presentation F i) :=
  ∀ b, Split b → Late clock i b → Chain (D.read link b) R

theorem Unused.pair (h : Unused D link clock R)
    (pos : 1 ≤ i) (cover : Relative.Cover (Cond _ R)) (later : Late clock (Order.succ i) b)
    {I Y : Type} (q : I → Cond _ R) (l : I → Y) (s t : I → Packet X link)
    (now : ∀ j, ∀ a ∈ (s j).data, clock a.1 = i)
    (ok : ∀ j, D.Known (q j).plan (s j)) (fit : ∀ j, (D.read link b).fit (q j).plan (t j))
    {p : Cond _ R} (big : Big q l p) :
    ∃ j k, l j ≠ l k ∧ Continuum.Compatible (q j) (q k) ∧
      Continuum.Compatible (s j,t j) (s k,t k) := by
  obtain ⟨J,f,v,u,r,le,g,_,_,dis⟩ := Relative.delta cover (fun j => (s j).sites) big
  let cut (j : J) := (s (f j)).cut r
  have apart (j : J) : Continuum.Compatible (cut j) (t (f j)) := by
    apply Packet.apart
    intro a ha c hc e
    have eq := now (f j) a ((s (f j)).cut_le r ha)
    have late := later _ ((fit (f j)).1 (Packet.pin hc))
    rw [← e,eq] at late
    exact (Order.lt_succ i).not_ge late
  let mix (j : J) := (cut j).join _ (apart j)
  let K := (r ×ˢ (Finset.univ : Finset Bool)) ∪ b
  let sign (j : J) : ↥K.powerset := ⟨(mix j).pins,Finset.mem_powerset.mpr (by
    rw [show (mix j).pins = _ from Packet.join_pins _ _ (apart j)]
    exact Finset.union_subset_union (Packet.cut_pins _ _) (fit _).1)⟩
  obtain ⟨m,w,_,many⟩ := cover.thin sign g
  let T := {j | sign j = m}
  obtain ⟨j,_⟩ := many.one
  have same (k : T) : (mix k).pins = m.val := congrArg Subtype.val k.property
  have split : Split m.val := (same j) ▸ (mix j).split
  have late : Late clock i m.val := by
    rw [← same j]
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_union.mp hx with e|e
    · exact (now _ _ ((s (f j)).cut_le r e)).ge
    exact (Order.le_succ i).trans (later _ ((fit _).1 (Packet.pin e)))
  have yes (k : T) : (D.read link m.val).fit (v k).plan (mix k) := by
    refine ⟨(same k).le,?_⟩
    intro x hx
    apply D.down (through_shrink F pos (le k))
    · rcases Finset.mem_union.mp hx with a|a
      · exact ok _ _ ((s _).cut_le r a)
      exact (fit _).2 x a
  obtain ⟨a,c,n,comp,⟨z,lz,rz⟩⟩ := h m split late (fun j : T => v j)
    (fun j => l (f j)) (fun j => mix j) yes many
  have ne : a.val ≠ c.val := fun e => n (congrArg (l ∘ f) e)
  have root := dis _ _ ne comp
  obtain ⟨x,lx,rx⟩ := Packet.from_root root
    ⟨z,lz.trans (Packet.join_left _ _ (apart _)),rz.trans (Packet.join_left _ _ (apart _))⟩
  exact ⟨f a,f c,n,Relative.weaken comp (le _) (le _),(x,z),
    ⟨lx,lz.trans (Packet.join_right _ _ (apart _))⟩,
    ⟨rx,rz.trans (Packet.join_right _ _ (apart _))⟩⟩

open Moore.Iteration.Chart Moore.Successor Moore.Reading Ordinal
variable {H : Skeleton A L B} {M : O → Signals A L}
  {D' : Record (H.language M) X Z} {R' : Presentation (H.language M) i}

/-- Interface to the placement of finite instructions in syntactic labels. -/
structure Letter (H : Skeleton A L B) (M : O → Signals A L)
    (D : Record (H.language M) X Z) (link : Z → Z → Prop) (clock : X → O)
    {i : O} (R : Presentation (H.language M) i) where
  read : Option L → Packet X link
  now : ∀ p, Good (H.language M) (Order.succ i) p →
    ∀ a ∈ (read (p.data (Order.succ i)).block).data, clock a.1 = i
  known : ∀ (q : Cond _ R) p, Good (H.language M) (Order.succ i) p →
    Through (H.language M) i q.plan p → D.Known q.plan (read (p.data (Order.succ i)).block)
  merge : ∀ (q : Cond _ R) p r, Good (H.language M) (Order.succ i) p →
    Good (H.language M) (Order.succ i) r →
    Through (H.language M) i q.plan p → Through (H.language M) i q.plan r →
    Continuum.Compatible (read (p.data (Order.succ i)).block) (read (r.data (Order.succ i)).block) →
      ∃ e, (M (Order.succ i)).accepts e q.plan ∧
        H.value (Order.succ i) e ≤ H.value (Order.succ i) (p.data (Order.succ i)).block ∧
        H.value (Order.succ i) e ≤ H.value (Order.succ i) (r.data (Order.succ i)).block

variable {X₀ Z₀ J U : Type} [PartialOrder X₀] [OrderBot X₀] [Preorder U]
  {a b₀ c : O} {hc : ω₁ < c} {K : Key} {P : Stage X₀ Z₀ J a b₀ hc K}
  {g : Gate (H.language M) U}

theorem Letter.picks (l : Letter H M D' link clock R') (h : Unused D' link clock R')
    (pos : 1 ≤ i) (cover : Relative.Cover (Cond _ R')) (later : Late clock (Order.succ i) b)
    (pack : U → Packet X link) (fits : ∀ p t, g.fit p t → (D'.read link b).fit p (pack t))
    (proj : ∀ s t, Continuum.Compatible (pack s) (pack t) → Continuum.Compatible s t)
    (V : Chart (H.language M) i P)
    (E : DenseFamily A L U) (valid : ∀ p t, E p t → g.fit p t) : Nonempty (V.Picks R' E) := by
  let code (x : Answer A L X₀ Z₀ J U) :=
    (l.read (x.recd.data (Order.succ i)).block,pack x.aux)
  have pair (r : Query X₀ Z₀ J) {I : Type}
      (q : I → Cond _ R') (x : I → Answer A L X₀ Z₀ J U)
      (ok : ∀ j, V.Accept E r (q j) (x j)) {p} (big : Big q id p) :
      ∃ j k, j ≠ k ∧ Continuum.Compatible (q j) (q k) ∧
        Continuum.Compatible (code (x j)) (code (x k)) := by
    exact h.pair pos cover later q id (fun j => (code (x j)).1) (fun j => (code (x j)).2)
      (fun j => l.now _ (ok j).1)
      (fun j => l.known _ _ (ok j).1 (ok j).2.2.1)
      (fun j => fits _ _ (g.down (through_shrink _ pos (ok j).2.2.1)
        (valid _ _ (ok j).2.1))) big
  choose W good hit using fun r => sparseSelector code (V.Accept E r)
    (fun _ _ a x => Accept.down V E r x a) (pair r)
  refine ⟨⟨W,good,?_⟩⟩
  intro r p x mx
  obtain ⟨q,k,y,my,⟨z,t⟩,zx,zy⟩ := hit _ _ _ mx
  have a := Accept.down V E r x k mx
  have d := good _ _ _ my
  obtain ⟨s,sl,sr⟩ := proj x.aux y.aux ⟨t,zx.2,zy.2⟩
  obtain ⟨e,ok,u,v⟩ := l.merge q _ _ a.1 d.1 a.2.2.1 d.2.2.1 ⟨z,zx.1,zy.1⟩
  exact ⟨q,k,y,my,e,s,ok,u,v,sl,sr⟩

open Moore.Iteration.Skolem
variable {G : Geometry (H.language M)}

def trivialGate (F : Language A L W B) : Gate F Unit :=
  ⟨fun _ _ => True,fun _ _ => trivial,fun _ => ⟨(),trivial⟩⟩

/-- The same successor argument applies with no external diagram and
with any fixed finite assignment of future sides. -/
def Advances (D : Record (H.language M) X Z) (link : Z → Z → Prop) (clock : X → O)
    (G : Geometry (H.language M)) (i : O) :=
  (∀ C, Next (trivialGate _) G C i) ∧
    ∀ b, Late clock (Order.succ i) b → ∀ C, Next (D.read link b) G C i

theorem Letter.advances (l : Letter H M D' link clock R') (h : Unused D' link clock R')
    (base : Base G i) (V : Chart (H.language M) i P)
    (setup : Setup V R') (cuts : Game.Cuts a b₀ c) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond _ R')) (sm : κ ≤ Order.cof a.ToType) :
    Advances D' link clock G i := by
  constructor
  · intro C
    apply HighSecond.next_step V G C setup cuts base cc sm
    exact l.picks h base.1 (base.cover R') (b := ∅) (by simp [Late]) (fun _ => ⊤)
      (fun _ _ _ => by simp [Record.read,Record.Known,Packet.pins,Packet.top_data])
      (fun s t _ => ⟨(),by cases s; exact le_rfl,by cases t; exact le_rfl⟩) V
  intro b late C
  apply HighSecond.next_step V G C setup cuts base cc sm
  exact l.picks h base.1 (base.cover R') late id (fun _ _ a => a) (fun _ _ a => a) V

/-- No bare-ground tree property enters this induction. The countable
sealing requirement at stage one is the only starting hypothesis. -/
theorem simultaneous {length : O}
    (unit : ∀ C, Starts (trivialGate _) G C)
    (boards : ∀ b, Split b → Late clock 1 b → ∀ C, Starts (D'.read link b) G C)
    (step : ∀ i, 1 ≤ i → i < length → Base G i →
      (∀ R : Presentation _ i, Unused D' link clock R) → Advances D' link clock G i) :
    ∀ i, 1 ≤ i → i ≤ length → Base G i ∧ ∀ R : Presentation _ i, Unused D' link clock R := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro pos lim
    have move (j) (p : 1 ≤ j) (l : j < i) : Advances D' link clock G j := by
      have prev := ih _ l p (l.le.trans lim)
      exact step j p (l.trans_le lim) prev.1 prev.2
    constructor
    · obtain ⟨C⟩ := choose_antichains Unit
      have built : Built (trivialGate _) G C i := fun j p l => (move _ p l).1 C
      exact ⟨pos,_,C,built.holds (H.persistent M) pos (unit C)⟩
    intro R b s late
    obtain ⟨C⟩ := choose_antichains (Packet X link)
    have old (j) (l : j ≤ i) : Late clock j b :=
      fun a h => l.trans (late a h)
    have built : Built (D'.read link b) G C i :=
      fun j p l => (move _ p l).2 b (old _ (Order.succ_le_of_lt l)) C
    intro I Y q l d yes p big
    exact (built.holds R.persistent pos (boards b s (old _ pos) C)).chain R pos (D'.joins _ _) q l d yes big

end
end PaperII.HighSecond
