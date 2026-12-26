import Moore.Game
import Moore.IterationNames

/-!
# Finite games before forcing

Each existential move can strengthen the current condition. At every
request one must be able to do this densely. The chain condition bounds
a maximal antichain of failing requests, giving a single ground request
which works below *all* conditions.
-/
namespace Moore.Game.Forced
open Reading Cardinal Set Continuum
noncomputable section

variable {Q A B C : Type} [Preorder Q] [LinearOrder A] [LinearOrder B] [LinearOrder C]
  {κ : Cardinal.{0}}

/-- Replying densely to one fixed request. -/
def Move (R : A → A → A → Q → Prop) (a : A) (q : Q) : Prop :=
  ∀ u ≤ q, ∃ v ≤ u, ∃ x e, a ≤ x ∧ x < e ∧ R a x e v

theorem Move.down {R : A → A → A → Q → Prop} {a : A} {q u : Q}
    (h : Move R a q) (le : u ≤ q) : Move R a u :=
  fun _ ht => h _ (ht.trans le)

theorem Move.now {R : A → A → A → Q → Prop} {a x e : A} {q : Q}
    (ax : a ≤ x) (xe : x < e) (h : ∀ v ≤ q, R a x e v) : Move R a q :=
  fun v hv => ⟨v,le_rfl,x,e,ax,xe,h _ hv⟩

theorem Move.weaken {R T : A → A → A → Q → Prop} {a b : A} {q : Q}
    (h : Move R b q) (ab : a ≤ b) (le : ∀ p e t, R b p e t → T a p e t) :
    Move T a q := by
  intro v hv
  obtain ⟨t,ht,p,e,hp,he,w⟩ := h v hv
  exact ⟨t,ht,p,e,ab.trans hp,he,le p e t w⟩

theorem critical (cc : ChainCondition κ Q) (small : κ ≤ Order.cof A)
    (R : A → A → A → Q → Prop)
    (weak : ∀ a b, a ≤ b → ∀ p e v, R b p e v → R a p e v) :
    ∃ d, ∀ a ≥ d, ∀ q, Move R a q → ∀ b, Move R b q := by
  let bad := {u : Q | ∃ b, ∀ v ≤ u, ¬ Move R b v}
  obtain ⟨s,sub,anti,mx⟩ := Continuum.antichain bad
  choose b hb using fun v : s => show ∃ b, ∀ t ≤ v.val, ¬ Move R b t from sub v.property
  obtain ⟨d,hd⟩ := strict_bound ((Moore.Iteration.antichain_small cc anti).trans_le small) b
  refine ⟨d,?_⟩
  intro a ha q h k u hu
  by_contra no
  have bu : u ∈ bad := by
    refine ⟨k,fun v hv m => ?_⟩
    obtain ⟨t,ht,r⟩ := m _ le_rfl
    exact no ⟨t,ht.trans hv,r⟩
  obtain ⟨v,hv,t,tu,tv⟩ := mx _ bu
  let i : s := ⟨v,hv⟩
  have ba := (hd i).le.trans ha
  exact hb i _ tv ((h.down (tu.trans hu)).weaken ba (weak _ _ ba))

/-- The bounded game, with a ground payoff predicate on conditions. -/
def win (P : Position A B C → Q → Prop) (s : Position A B C) : ℕ → Q → Prop
  | 0 => P s
  | n+1 => fun q => ∀ a, Move (fun a p e u =>
      ∀ b, Move (fun b x f v =>
      ∀ c, Move (fun c y g =>
      win P (play s (a,b,c) (p,x,y) (e,f,g)) n) c v) b u) a q

def PayDown (P : Position A B C → Q → Prop) :=
  ∀ s u v, v ≤ u → P s u → P s v

def PayWeak (P : Position A B C → Q → Prop) :=
  ∀ s t, Weaker s t → ∀ u, P t u → P s u

theorem down {P : Position A B C → Q → Prop} (d : PayDown P)
    {s : Position A B C} {n : ℕ} {q u : Q} (w : win P s n q) (le : u ≤ q) : win P s n u := by
  cases n with
  | zero => exact d _ _ _ le w
  | succ n => exact fun a => (w a).down le

theorem weaken {P : Position A B C → Q → Prop} (h : PayWeak P)
    {s t : Position A B C} (w : Weaker s t) {n : ℕ} {q : Q}
    (ht : win P t n q) : win P s n q := by
  induction n generalizing s t q with
  | zero => exact h s t w q ht
  | succ n ih =>
    intro a
    apply (ht a).weaken le_rfl
    intro p e u m b
    apply (m b).weaken le_rfl
    intro x f v l c
    apply (l c).weaken le_rfl
    intro y g z k
    exact ih (w.play (le_refl (a,b,c)) _ _) k

theorem dominate (K : Sizes A B C) (cc : ChainCondition κ Q) (sm : κ ≤ Order.cof A)
    (P : I → Position A B C → Q → Prop)
    (hd : ∀ ν, PayDown (P ν)) (hp : ∀ ν, PayWeak (P ν))
    (s : Position A B C) (n : ℕ) :
    ∃ l : Triple A B C, ∀ ν p e, l ≤ p → Below p e → ∀ u,
      win (P ν) (play s l p e) n u → win (P ν) s (n+1) u := by
  let R (ν : I) (a p e : A) (b x f : B) (c y g : C) :=
    win (P ν) (play s (a,b,c) (p,x,y) (e,f,g)) n
  let T (ν : I) (a p e : A) (b x f : B) (v : Q) :=
    ∀ c, Move (R ν a p e b x f) c v
  let U (ν : I) (a p e : A) (u : Q) := ∀ b, Move (T ν a p e) b u
  have w : Weaker s s := ⟨⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩,⟨rfl,rfl,Subset.rfl⟩⟩
  have sub (ν : I) (a a' : A) (ha : a ≤ a') (p e : A)
      (b b' : B) (hb : b ≤ b') (x f : B)
      (c c' : C) (hc : c ≤ c') (y g : C) (v : Q) :
      R ν a' p e b' x f c' y g v → R ν a p e b x f c y g v :=
    weaken (hp ν) (w.play (show (a,b,c) ≤ (a',b',c') from ⟨ha,hb,hc⟩) _ _)
  have subT (ν : I) (a a' : A) (ha : a ≤ a') (p e : A)
      (b b' : B) (hb : b ≤ b') (x f : B) (v : Q) :
      T ν a' p e b' x f v → T ν a p e b x f v :=
    fun t c => (t c).weaken le_rfl (sub ν _ _ ha p e _ _ hb x f c c le_rfl)
  have subU (ν : I) (a a' : A) (ha : a ≤ a') (p e : A) (u : Q) :
      U ν a' p e u → U ν a p e u :=
    fun t b => (t b).weaken le_rfl (subT ν _ _ ha p e b b le_rfl)
  have smB := sm.trans ((cof_bound A).trans K.b.le)
  have smC := smB.trans ((cof_bound B).trans K.c.le)
  choose a ha using fun ν => critical cc sm (U ν) (subU ν)
  obtain ⟨a',ha'⟩ := strict_bound (Branches.level_card.trans_lt K.a) a
  choose b hb using fun ν p e => critical cc smB (T ν a' p e) (subT ν a' a' le_rfl p e)
  obtain ⟨b',hb'⟩ := strict_bound K.second (fun i => b i.1 i.2.1 i.2.2)
  choose c hc using fun ν p e x f => critical cc smC (R ν a' p e b' x f)
    (sub ν a' a' le_rfl p e b' b' le_rfl x f)
  obtain ⟨c',hc'⟩ := strict_bound K.third
    (fun i => c i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  refine ⟨(a',b',c'),?_⟩
  rintro ν ⟨p,x,y⟩ ⟨e,f,g⟩ hl hn u h
  apply ha ν a' (ha' ν).le u
  apply Move.now hl.1 hn.1
  intro v hv
  apply hb ν p e b' (hb' (ν,p,e)).le v
  apply Move.now hl.2.1 hn.2.1
  intro t ht
  apply hc ν p e x f c' (hc' (ν,p,e,x,f)).le t
  exact Move.now hl.2.2 hn.2.2 (fun z hz => down (hd ν) h (hz.trans (ht.trans hv)))

variable [WellFoundedLT A] [WellFoundedLT B] [WellFoundedLT C]

/-- Fixed ground histories at each horizon, uniformly for all conditions. -/
theorem diagonal (K : Sizes A B C) (cc : ChainCondition κ Q) (sm : κ ≤ Order.cof A)
    (P : I → Position A B C → Q → Prop)
    (hd : ∀ ν, PayDown (P ν)) (hp : ∀ ν, PayWeak (P ν)) (n : ℕ) :
    ∃ H : I → Position A B C, Stable H ∧
      ∀ ν q, P ν (H ν) q → win (P ν) initial n q := by
  have main (m : ℕ) :
      ∃ F, ∀ H : I → Position A B C, Stable H → Ready H F →
        ∃ T : I → Position A B C, Stable T ∧
          ∀ ν q, P ν (T ν) q → win (P ν) (H ν) m q := by
    induction m with
    | zero =>
      choose F _ using fun s => dominate K cc sm P hd hp s 0
      exact ⟨F,fun H h _ => ⟨H,h,fun _ _ w => w⟩⟩
    | succ m ih =>
      obtain ⟨G,hG⟩ := ih
      choose F hF using fun s => dominate K cc sm P hd hp s m
      refine ⟨F,?_⟩
      intro H h r
      obtain ⟨p,e,hpe,stable,ready⟩ := advance K G h r
      obtain ⟨T,hT,w⟩ := hG _ stable ready
      exact ⟨T,hT,fun ν q y => hF (H ν) ν p (e ν) (hpe ν).1 (hpe ν).2 q (w ν q y)⟩
  obtain ⟨F,hF⟩ := main n
  have supported (D : Type) : Supported (fun _ => (Track.empty : Track D)) :=
    ⟨⟨∅,finite_empty,fun _ => rfl⟩, fun _ _ => ClubFor.all fun _ _ _ h => h⟩
  have prepared {D : Type} [LinearOrder D] (l : D) :
      Prepared (fun _ => (Track.empty : Track D)) (fun _ => l) :=
    ⟨l,fun _ => le_rfl,fun _ _ => ClubFor.all fun _ _ _ _ h => by cases h⟩
  exact hF (fun _ => initial) ⟨supported A,supported B,supported C⟩
    ⟨prepared (F initial).1,prepared (F initial).2.1,prepared (F initial).2.2⟩


omit [LinearOrder A] [WellFoundedLT A] in
theorem avoid {H : I → Track A} (h : Supported H) (x : A) :
    ClubFor (fun ν => x ∉ (H ν).gaps) := by
  have t : Small (fun _ => ({x} : Set A)) :=
    ⟨fun _ => countable_singleton x,fun _ l _ m => ⟨_,l.1.choose_spec,m⟩⟩
  exact (h.gap _ t).mono (fun _ w => w _ (mem_singleton _))

end
end Moore.Game.Forced
