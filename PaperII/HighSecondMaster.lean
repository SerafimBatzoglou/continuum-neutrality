import Neutral.LocalResult

/-! # Product masters after the preparatory letter

In the original prepared-model calculation a master works against every
condition of a fixed auxiliary poset. Here a finite diagram for an unused
site has to agree with the preparation. Density and the master property
are required on these pairs. The first letter is responsible for sealing
the diagrams. Subsequent letters preserve this property.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Traces Set
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {α β : O} {M : Set A}

structure Gate (F : Language A L W B) (U : Type) where
  fit : Plan A L → U → Prop
  down : ∀ {p q t}, Through F 1 q p → fit p t → fit q t
  empty : ∀ p, ∃ t, fit p t

variable (g : Gate F U) (N : Elementary F M U)

def Regional (α : O) (D : DenseFamily A L U) : Prop :=
  ∀ p, Good F α p → ∀ t, g.fit p t →
    ∃ r u, Good F α r ∧ Through F α r p ∧ u ≤ t ∧ g.fit r u ∧ D r u

def Settled (α : O) (q : Plan A L) : Prop :=
  ∀ D, N.knowsD D → Regional g α D → ∀ s : U, g.fit q s →
    ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F α r ∧ D r t ∧
      Compatible F α q r ∧ ∃ z, z ≤ s ∧ z ≤ t

def Initial (q : Plan A L) : Prop :=
  ∀ p, Good F 1 p → Through F 1 p q → Settled g N 1 p

def Master (α : O) : Prop :=
  ∀ q, Good F α q → Contains F M α q → Initial g N q → Settled g N α q

theorem at_one : Master g N 1 :=
  fun q h _ seed => seed q h (through_self F _ _)

variable {g N}

theorem Initial.down {p q : Plan A L} (h : Initial g N q)
    (hf : Persistent F) (l : Through F 1 p q) : Initial g N p :=
  fun z hz u => h z hz (through_trans F hf u l)

theorem Regional.project {D : DenseFamily A L U} (hd : Regional g α D)
    (hf : Persistent F) (pos : 1 ≤ β) (hb : β ≤ α)
    {e : Plan A L} (he : Good F α e) :
    Regional g β (Project F α β e D) := by
  intro p hp s ok
  by_cases h : Compatible F β p e
  · obtain ⟨v,hv,hvp,hve⟩ := h
    obtain ⟨u,hu,hue,huv⟩ := reduction F hf hb he hv hve
    have fit := g.down (through_shrink F pos (through_trans F hf huv hvp)) ok
    obtain ⟨r,t,hr,hru,ht,fr,dr⟩ := hd u hu s fit
    obtain ⟨w,hw,hwr,_⟩ := restrict F hf hb hr
    have hwv := through_trans F hf hwr (through_trans F hf (through_shrink F hb hru) huv)
    exact ⟨w,t,hw,through_trans F hf hwv hvp,ht,g.down (through_shrink _ pos hwr) fr,hw,
      Or.inr ⟨r,hr,through_trans F hf hru hue,hwr,dr⟩⟩
  exact ⟨p,s,hp,through_self F β p,le_rfl,ok,hp,Or.inl h⟩

theorem at_limit (hf : Persistent F)
    (lim : Order.IsSuccLimit α) (z : F.obj 0 ∈ M)
    (succ : ∀ b < α, F.obj b ∈ M → F.obj (Order.succ b) ∈ M)
    (ha : F.obj α ∈ M)
    (ih : ∀ β < α, 1 ≤ β → F.obj β ∈ M → Master g N β) : Master g N α := by
  intro q hq mq seed D nd hd s fit
  obtain ⟨γ,hγ⟩ := has_cut F lim.bot_lt (fun _ h => lim.succ_lt h) z succ
  obtain ⟨b,hb,nb,e,ie,he,hqe,reduce⟩ := limit_reduction F hf N.model hγ hq mq
  let β := max b 1
  have one : (1 : O) < α := by simpa using lim.succ_lt (show 0 < α from lim.bot_lt)
  have m1 : F.obj 1 ∈ M := by simpa using succ 0 lim.bot_lt z
  have mb : F.obj β ∈ M := by
    unfold β
    rcases max_choice b (1 : O) with h|h
    · rw [h]; exact nb
    rw [h]; exact m1
  have pos : 1 ≤ β := le_max_right _ _
  have lt : β < α := max_lt hb one
  obtain ⟨p,hp,hpq,_⟩ := restrict F hf lt.le hq
  have mp := contains_mono F hpq (M := M) (fun k hk => mq k (hk.trans lt.le))
  have ne := N.pack e ie
  obtain ⟨v,t,nv,nt,_,hvt,⟨u,hu,hup,huv⟩,hst⟩ := ih β lt pos mb p hp mp
    (seed.down hf (through_shrink _ pos hpq)) _ (N.project _ _ _ _ ha mb ne nd)
    (hd.project hf pos lt.le he) s (g.down (through_shrink _ pos hpq) fit)
  have huq := through_trans F hf hup hpq
  have hve : Compatible F β v (bare e) :=
    ⟨u,hu,huv,through_trans F hf huq (through_shrink F lt.le hqe)⟩
  obtain ⟨r,nr,hr,hre,hvr,dr⟩ := N.reflect _ _ _ _ _ _ ha mb ne nd nv nt
    (hvt.2.resolve_left (fun h => h hve))
  have small : b ≤ β := le_max_left _ _
  obtain ⟨u',hu',l,_⟩ := restrict F hf small hu
  exact ⟨r,t,nr,nt,hr,dr,reduce r hr (N.unpack α r hr nr) hre
    ⟨u',hu',through_trans _ hf l (through_shrink F small huq),
      through_trans _ hf l (through_shrink F small (through_trans F hf huv hvr))⟩,hst⟩

variable {G : Geometry F} {C : AntichainChoice U} {S : Set (Tag A L U)} {i : O}

def Next (g : Gate F U) (G : Geometry F) (C : AntichainChoice U) (i : O) : Prop :=
  Often fun S => ∀ h : Standard G C S, F.obj i ∈ objects S →
    Master g h.elementary i → Master g h.elementary (Order.succ i)

def Built (g : Gate F U) (G : Geometry F) (C : AntichainChoice U) (α : O) : Prop :=
  ∀ i, 1 ≤ i → i < α → Next g G C i

theorem Built.master (b : Built g G C α) (hf : Persistent F) (pos : 1 ≤ α) :
    Often fun S => ∀ h : Standard G C S, F.obj α ∈ objects S →
      Master g h.elementary α := by
  let E (s : Set (Tag A L U)) := {i | 1 ≤ i ∧ i < α ∧ F.obj i ∈ objects s}
  let P (i : O) (s : Set (Tag A L U)) :=
    1 ≤ i → i < α → ∀ h : Standard G C s, F.obj i ∈ objects s →
      Master g h.elementary i → Master g h.elementary (Order.succ i)
  have all (i : O) : Often (P i) := by
    by_cases h : 1 ≤ i ∧ i < α
    · exact (b i h.1 h.2).mono (fun _ m _ _ => m)
    apply Often.all
    intro s _ e j
    exact (h ⟨e,j⟩).elim
  obtain ⟨f,cl⟩ := Often.finite E (fun _ cnt =>
    ((objects_countable cnt).preimage F.ord_inj).mono (fun _ h => h.2.2))
    (fun _ i m => ⟨{Tag.raw (F.obj i)},singleton_subset_iff.mpr m.2.2,finite_singleton _,
      m.1,m.2.1,mem_singleton _⟩) all
  refine ⟨f,?_⟩
  intro s cnt closed h mem
  have steps := cl s cnt closed
  suffices ∀ β ≤ α, 1 ≤ β → F.obj β ∈ objects s → Master g h.elementary β from
    this _ le_rfl pos mem
  intro β hb low mb
  induction β using Ordinal.limitRecOn with
  | zero => exact absurd low one_pos.not_ge
  | add_one i ih =>
    by_cases e : i = 0
    · subst i; simpa using at_one g h.elementary
    have hi := (Order.lt_succ i).trans_le hb
    have mi := h.pred mb
    have ip : 1 ≤ i := by simpa using Order.succ_le_of_lt (show 0 < i from bot_lt_iff_ne_bot.mpr e)
    exact steps i ⟨ip,hi,mi⟩ ip hi h mi (ih hi.le ip mi)
  | limit i lim ih =>
    exact at_limit hf lim h.zero (fun _ _ => h.succ) mb
      (fun j lt => ih j lt (lt.le.trans hb))

/-- Sealing can be coordinated with all side generators of an internal
condition. Only the letter at level one occurs in `Initial`. -/
def Starts (g : Gate F U) (G : Geometry F) (C : AntichainChoice U) : Prop :=
  Often fun S => ∀ h : Standard G C S, ∀ β : O, 1 ≤ β →
    ∀ p, Good F β p → h.elementary.knows p →
      ∃ q, Good F β q ∧ Through F β q p ∧ Contains F (objects S) β q ∧
        Initial g h.elementary q

/-- The form of the induction hypothesis needed at non-initial stages. -/
def Holds (g : Gate F U) (G : Geometry F) (C : AntichainChoice U) (i : O) : Prop :=
  Often fun S => ∀ h : Standard G C S, F.obj i ∈ objects S →
    ∀ p, Good F i p → h.elementary.knows p →
      ∃ q, Good F i q ∧ Through F i q p ∧ Contains F (objects S) i q ∧
        ∀ r, Good F i r → Through F i r q → Settled g h.elementary i r

theorem Built.holds (b : Built g G C i) (hf : Persistent F) (pos : 1 ≤ i)
    (start : Starts g G C) : Holds g G C i := by
  apply (start.and (b.master hf pos)).mono
  rintro s ⟨a,m⟩ h mi p hp np
  obtain ⟨q,hq,l,c,e⟩ := a h i pos p hp np
  exact ⟨q,hq,l,c,fun r hr u => m h mi r hr (contains_mono _ u c)
    (e.down hf (through_shrink _ pos u))⟩

/-- Ordinary dense sets are the special case with no diagram constraints. -/
theorem Settled.apply {p : Plan A L} (h : Settled g N i p)
    (pos : 1 ≤ i) (D : DenseFamily A L U) (n : N.knowsD D) (d : Dense F i D)
    (alone : ∀ p s t, D p s → D p t) :
    ∃ r t, N.knows r ∧ N.knowsU t ∧ Good F i r ∧ D r t ∧ Compatible F i p r := by
  obtain ⟨u,a⟩ := g.empty p
  have reg : Regional g i D := by
    intro p hp t e
    obtain ⟨r,s,hr,l,_,k⟩ := d p hp t
    exact ⟨r,t,hr,l,le_rfl,g.down (through_shrink _ pos l) e,alone _ s t k⟩
  obtain ⟨r,t,x,y,z,w,c,_⟩ := h D n reg u a
  exact ⟨r,t,x,y,z,w,c⟩

def Base (G : Geometry F) (i : O) : Prop :=
  1 ≤ i ∧ ∃ (g : Gate F Unit) (C : AntichainChoice Unit), Holds g G C i

end
end PaperII.HighSecond
