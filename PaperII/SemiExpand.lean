import PaperII.SemiResolution

/-! # Resolving all remaining rows simultaneously -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

namespace Codes
variable (c : Codes L)

theorem records_mono (h : c.records s m) (l : m ⊆ U) : c.records s U :=
  ⟨h.1,fun a => l (h.2 a)⟩

structure Local (c : Codes L) (W : Run L) (A : Set (Stage θ)) (m : Model L) : Prop where
  fixes : ∀ U r, m ⊆ U → Fixed W U A r → Fixed W (c.expand W A r m) A r
  keep : ∀ r, Fixed W m A r → c.expand W A r m ⊆ m
  more : ∀ r, m ⊆ c.expand W A r m
  families : ∀ s, c.records s m → ∀ r, c.records (c.expand W A r '' s) (c.expand W A r m)

theorem local_rule (W : Run L) :
    Often fun m => ∀ A ∈ spans m, Lower A → TotalAt W A → c.Local W A m := by
  refine visit (si (L := L)) ?_
  intro A
  by_cases h : Lower A ∧ TotalAt W A
  · exact ((c.resolve W A).and ((c.retain W A).and
      ((c.base W A).and (c.ticket_rule W A h.1 h.2)))).mono
        fun _ ⟨a,b,d,e⟩ _ _ => ⟨a,b,d,e⟩
  exact Often.all fun _ _ a b => (h ⟨a,b⟩).elim

def Respects (c : Codes L) (W : Run L) (T : MasterTest L) (m : Model L) :=
  ∀ A ∈ spans m, ∀ t, c.Settled W A t m → T m A t →
    ∀ B p, T (c.expand W A t m) B p → T m B p

structure Rich (c : Codes L) (W : Run L) (T : MasterTest L) (D : Set (Stage θ))
    (ok : Model L → Prop) : Prop where
  count : ∀ m, ok m → m.Countable
  control : ∀ m, ok m → Controls W D m
  local_rule : ∀ m, ok m → ∀ A ∈ spans m, Lower A → TotalAt W A → c.Local W A m
  extend : ∀ m, ok m → ∀ A ∈ spans m, ∀ t, ok (c.expand W A t m)
  holds : ∀ m, ok m → c.Respects W T m
  demand : ∀ m, ok m → ∀ s, c.records s m →
    ∀ B ∈ spans m, ∀ p ∈ plans m, demands W T s B p ∈ groups m

theorem rich (h : Often (Controls W D)) (t : Often (c.Respects W T))
    {P : Model L → Prop} (o : Often P) :
    ∃ ok, Often ok ∧ (∀ m, ok m → P m) ∧ c.Rich W T D ok := by
  have d := c.visit_records (fun s m => ∀ B ∈ spans m, ∀ p ∈ plans m,
      demands W T s B p ∈ groups m)
    (fun s _ => visit si fun B => visit pi fun p => Often.include_one (many (demands W T s B p)))
  have b := (Often.all (P := fun m : Model L => m.Countable) fun _ w => w).and h
  obtain ⟨ok,u,y,e⟩ := c.lift_closed W ((b.and (c.local_rule W)).and ((t.and d).and o))
  refine ⟨ok,u,fun _ m => (y _ m).2.2,?_⟩
  exact ⟨fun _ m => (y _ m).1.1.1,fun _ m => (y _ m).1.1.2,fun _ m => (y _ m).1.2,e,
    fun _ m => (y _ m).2.1.1,fun _ m => (y _ m).2.1.2⟩

end Codes

variable {J : Type} [LinearOrder J] {M N : J → Model L} {j : J}

variable {c : Codes L}

theorem Codes.Rich.expand_tower (h : c.Rich W T D ok)
    (down : Down W T) (ou : ok U) (act : Active ok c.records U M j)
    (ha : A ∈ spans (M j)) (a : Lower A) (tot : TotalAt W A)
    (g : GoodBase W T U M j A p r) :
    ∃ t, Le W A t r ∧ ∃ N, Expanded W T ok c.records U M j A t N := by
  obtain ⟨w,l,y⟩ := fixed_below a tot (h.control _ ou).cl.families g.1
  obtain ⟨t,e,v⟩ := c.settle a tot (h.count _ ou) w
  have f : Fixed W U A t := by
    intro E k d
    obtain ⟨x,n,o,s⟩ := y E k d
    exact ⟨x,n,o,v.trans s⟩
  let F := c.expand W A t
  have localU := h.local_rule _ ou _ (act.sub _ le_rfl ha) a tot
  have inside : F U ⊆ U := localU.keep _ f
  have loc (i) (b : j ≤ i) := h.local_rule _ (act.good _ b) _
    (act.mono j i le_rfl b ha) a tot
  have known (s) (k : c.records s U) : c.records (F '' s) U :=
    c.records_mono (localU.families _ k t) inside
  refine ⟨t,v.trans l,F ∘ M,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun i b => h.extend _ (act.good _ b) _ (act.mono _ _ le_rfl b ha) t
  · exact fun i b => c.small W A t (act.count _ b)
  · exact fun i b => (c.mono W A t (act.sub _ b)).trans inside
  · exact fun i k b d => c.mono W A t (act.mono _ _ b d)
  · intro i k u b d n
    rw [image_comp]
    exact (loc _ ((b.trans d).trans n)).families _ (act.before _ _ _ b d n) t
  · intro i b
    constructor
    · rw [image_comp]
      exact known _ (act.known i b).1
    intro k d
    rw [image_comp]
    exact known _ ((act.known i b).2 _ d)
  · exact fun i b => (loc i b).fixes _ _ (act.sub _ b) f
  intro i b
  exact ⟨(loc i b).more _,h.holds _ (act.good _ b) _ (act.mono j i le_rfl b ha) t
    (fun z k => e z (act.sub _ b k)) (down (g.2.2 i b) (v.trans l))⟩

def LetterOK (W : Run L) (T : MasterTest L) (c : Codes L) (i : Stage θ) :=
  ∃ o, Often o ∧ ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J]
    (M : J → Model L) (j : J) (U : Model L), Active o c.records U M j →
    ∀ p ∈ plans (M j), ∀ r, Le W (Iio i) r p → (∀ k ≥ j, Fixed W (M k) (Iio i) r) →
      ∃ t, Le W (Iio i) t r ∧ Loose W T (M '' Ici j) (Iio i) (Iic i) p t

theorem Active.weaken {o : Model L → Prop} (h : Active ok K U M j)
    (u : ∀ i ≥ j, o (M i)) : Active o K U M j := ⟨u,h.count,h.sub,h.mono,h.before,h.known⟩

structure Inputs (W : Run L) (T : MasterTest L) (D : Set (Stage θ))
    (c : Codes L) : Prop where
  coded : Coded W D
  down : Down W T
  dense : ∀ m B p, (∀ v, Le W B v p → ∃ t, Le W B t v ∧ T m B t) → T m B p
  lift : ∀ i ∈ D, Lift (W.before i) (W i)
  via : Often fun m => ∀ A p, ordinary W m A p → T m A p
  respects : Often (c.Respects W T)
  total : ∀ A, Lower A → A ⊂ D → TotalAt W A
  one : ∀ i ∈ D, LetterOK W T c i

theorem Inputs.prepare (f : Inputs W T D c) {P : Model L → Prop} (h : Often P) :
    ∃ ok, Often ok ∧ (∀ m, ok m → P m) ∧ c.Rich W T D ok ∧
      ∀ U, ok U → Base W T D ok c.records U := by
  choose o v step using fun i : D => f.one i i.property
  let tag : D → Cell L := fun i => time i.val
  have inj : Function.Injective tag := fun _ _ e => Subtype.ext (ti e)
  obtain ⟨ok,k,g,y⟩ := c.rich (controls f.coded f.lift) f.respects
    (h.and (f.via.and (visit inj v)))
  refine ⟨ok,k,fun _ z => (g _ z).1,y,?_⟩
  intro U u
  refine ⟨f.coded,u,fun _ z => (y.control _ z).cl,f.down,fun _ z => (g _ z).2.1,
    f.dense,?_,?_,?_,?_,?_⟩
  · intro J _ _ M j a A b l s _ _ t
    exact y.expand_tower f.down u a b l (f.total _ l s) t
  · intro m h s a A ha B hb l b _ d p hp _ t e
    exact (y.control _ h).reflect f.coded f.down ha l b d hp (y.demand _ h _ a _ hb _ hp) t e
  · intro s a A ha B hb l b ab d p hp _ t lt e
    exact (y.control _ u).finish f.coded f.down f.dense ha hb l b ab d
      (y.demand _ u _ a _ hb _ hp) t lt e
  · intro m h _ a _ b l r n e _ p _ t g
    exact (y.control _ h).alone f.coded a b l r n e p t g
  intro i m J _ _ _ M j a z
  exact step ⟨i,m⟩ _ _ _ (a.weaken fun n l =>
    (g _ (a.good n l)).2.2 ⟨i,m⟩ (a.mono j n le_rfl l z))

end Outer

end
end PaperII.Towers
