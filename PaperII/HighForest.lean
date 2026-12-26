import PaperII.HighForestBase

/-! # Countable Boolean circuits for earlier events

The disjoint unions and the even-position layout follow Neutral.Circuit
and Neutral.Forest. Here a gate carries a prefix Boolean value in addition
to a menu entry. Its output and the joins over its children are taken in
the complete Boolean algebra of the whole random stage.
-/
namespace PaperII.HighRandom
open Continuum Moore Moore.Reading Moore.PsiBool Neutral
open scoped Classical
noncomputable section
variable {P X : Type} [Preorder P] {D : Data (Cond P X)} {δ : I}

namespace Forest

structure Tree (D : Data (Cond P X)) (δ : I) where
  A : Type
  small : Countable A
  root : A
  gate : A → Probability.Label δ
  par : A → Value P
  sub : A → A → Prop
  rank : A → I
  decrease : ∀ a b, sub a b → rank b < rank a
  val : A → Value (Cond P X)
  truth : ∀ a, val a = (BooleanTest.pull Cond.proj (par a) ⊔ source D (gate a))ᶜ ⊓
    (⨆ b : {b // sub a b}, val b.val)ᶜ

attribute [instance] Tree.small

variable {J : Type} [Countable J] (g : Probability.Label δ) (r : Value P)
  (c : J → Tree D δ)

abbrev Nodes := Σ j, (c j).A

def edge : Nodes c → Nodes c → Prop
  | ⟨j,a⟩,⟨i,b⟩ => ∃ e : i = j, (c j).sub a (e ▸ b)

def link : Option (Nodes c) → Option (Nodes c) → Prop
  | _,none => False
  | none,some ⟨j,a⟩ => a = (c j).root
  | some a,some b => edge c a b

def val (b : Nodes c) := (c b.1).val b.2

def joined : Option (Nodes c) → Value (Cond P X)
  | none => (BooleanTest.pull Cond.proj r ⊔ source D g)ᶜ ⊓
      (⨆ j, (c j).val (c j).root)ᶜ
  | some b => val c b

omit [Countable J] in
theorem root_sum :
    (⨆ b : {b // link c none b}, joined g r c b.val) = ⨆ j, (c j).val (c j).root := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨(_|⟨j,b⟩),h⟩
    · exact False.elim h
    change b = (c j).root at h
    subst b
    exact le_iSup (fun i => (c i).val (c i).root) j
  apply iSup_le
  intro j
  exact le_iSup_of_le ⟨some ⟨j,(c j).root⟩,rfl⟩ le_rfl

omit [Countable J] in
theorem children {j : J} (a : (c j).A) :
    (⨆ b : {b // edge c ⟨j,a⟩ b}, val c b.val) =
      ⨆ b : {b // (c j).sub a b}, (c j).val b.val := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨⟨i,b⟩,e,h⟩
    subst i
    exact le_iSup_of_le ⟨b,h⟩ le_rfl
  apply iSup_le
  rintro ⟨b,h⟩
  exact le_iSup_of_le ⟨⟨j,b⟩,rfl,h⟩ le_rfl

omit [Countable J] in
theorem inside {a : Nodes c} :
    (⨆ b : {b // link c (some a) b}, joined g r c b.val) =
      ⨆ b : {b // edge c a b}, val c b.val := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨(_|b),h⟩
    · exact False.elim h
    exact le_iSup_of_le ⟨b,h⟩ le_rfl
  apply iSup_le
  rintro ⟨b,h⟩
  exact le_iSup_of_le ⟨some b,h⟩ le_rfl

def nor : Tree D δ :=
  let f : Nodes c → I := fun b => (c b.1).rank b.2
  let t := Reading.bound (Set.countable_range f)
  { A := Option (Nodes c)
    small := inferInstance
    root := none
    gate := fun a => a.elim g (fun b => (c b.1).gate b.2)
    par := fun a => a.elim r (fun b => (c b.1).par b.2)
    sub := link c
    rank := fun a => a.elim t.choose f
    decrease := by
      rintro (_|⟨j,a⟩) (_|⟨i,b⟩) h
      · exact False.elim h
      · exact t.choose_spec _ ⟨⟨i,b⟩,rfl⟩
      · exact False.elim h
      obtain ⟨e,u⟩ := h
      subst i
      exact (c j).decrease a b u
    val := joined g r c
    truth := by
      rintro (_|⟨j,a⟩)
      · rw [root_sum]
        rfl
      rw [inside,children]
      exact (c j).truth a }

def Rep (D : Data (Cond P X)) (δ : I) (v : Value (Cond P X)) :=
  ∃ c : Tree D δ, c.val c.root = v

theorem complement {v : Value (Cond P X)} (h : Rep D δ v) : Rep D δ vᶜ := by
  obtain ⟨c,e⟩ := h
  refine ⟨nor .off ⊥ (fun _ : Unit => c),?_⟩
  change ((⊥ : Value (Cond P X)) ⊔ ⊥)ᶜ ⊓ (⨆ _ : Unit, c.val c.root)ᶜ = _
  simp [e]

theorem basic (g : Probability.Label δ) (r : Value P) :
    Rep D δ (BooleanTest.pull Cond.proj r ⊔ source D g) := by
  let u := BooleanTest.pull Cond.proj r ⊔ source D g
  let f : Empty → Tree D δ := Empty.elim
  have h : Rep D δ uᶜ := by
    refine ⟨nor g r f,?_⟩
    change uᶜ ⊓ (⨆ j, (f j).val (f j).root)ᶜ = uᶜ
    simp
  simpa only [compl_compl] using complement h

theorem compile {v : Value (Cond P X)} (h : Prior D (Set.Iio δ) v) : Rep D δ v := by
  induction h with
  | param u => simpa only [source,sup_bot_eq] using basic (D := D) (δ := δ) .off u
  | @seq i l k =>
    have e : (BooleanTest.pull Cond.proj (⊥ : Value P) : Value (Cond P X)) = ⊥ := rfl
    simpa only [e,bot_sup_eq,source] using basic (D := D) (δ := δ) (.history ⟨i,l⟩ k) ⊥
  | row l k j =>
    have e : (BooleanTest.pull Cond.proj (⊥ : Value P) : Value (Cond P X)) = ⊥ := rfl
    simpa only [e,bot_sup_eq,source] using basic (D := D) (δ := δ) (.ladder _ l k j) ⊥
  | compl _ ih => exact complement ih
  | @some J _ f _ ih =>
    unfold Rep at ih
    choose c hc using ih
    have u : Rep D δ (⨆ j, f j)ᶜ := by
      refine ⟨nor .off ⊥ c,?_⟩
      change ((⊥ : Value (Cond P X)) ⊔ ⊥)ᶜ ⊓ (⨆ j, (c j).val (c j).root)ᶜ = _
      simp [hc]
    simpa only [compl_compl] using complement u

section Simultaneous
variable (t : ℕ → Tree D δ)

theorem layout : ∃ u : ℕ → Nodes t, Function.Surjective u ∧
    ∀ k, u (k+k) = ⟨k,(t k).root⟩ := by
  have : Nonempty (Nodes t) := ⟨0,(t 0).root⟩
  obtain ⟨e,p⟩ := exists_surjective_nat (Nodes t)
  refine ⟨fun i => if i % 2 = 0 then ⟨i / 2, (t (i / 2)).root⟩ else e (i / 2),?_,?_⟩
  · intro a
    obtain ⟨n,rfl⟩ := p a
    refine ⟨2*n+1,?_⟩
    simp only [show (2*n+1) % 2 ≠ 0 by omega,↓reduceIte,show (2*n+1)/2 = n by omega]
  · intro k
    simp only [show (k+k) % 2 = 0 by omega,↓reduceIte]
    exact congrArg (fun i => (⟨i, (t i).root⟩ : Nodes t)) (show (k+k)/2 = k by omega)

def gate (b : Nodes t) := (t b.1).gate b.2
def parameter (b : Nodes t) := (t b.1).par b.2
def rank (b : Nodes t) := (t b.1).rank b.2

theorem drop (a b : Nodes t) (h : edge t a b) : rank t b < rank t a := by
  rcases a with ⟨j,a⟩
  rcases b with ⟨i,b⟩
  obtain ⟨e,l⟩ := h
  subst i
  exact (t j).decrease _ _ l

theorem truth (a : Nodes t) :
    val t a = (BooleanTest.pull Cond.proj (parameter t a) ⊔ source D (gate t a))ᶜ ⊓
      (⨆ b : {b // edge t a b}, val t b.val)ᶜ := by
  rcases a with ⟨j,a⟩
  rw [children]
  exact (t j).truth a

theorem reindex {u : ℕ → Nodes t} (h : Function.Surjective u) (i : ℕ) :
    (⨆ b : {b // edge t (u i) b}, val t b.val) =
      ⨆ j : {j // edge t (u i) (u j)}, val t (u j.val) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨b,l⟩
    obtain ⟨j,rfl⟩ := h b
    exact le_iSup_of_le ⟨j,l⟩ le_rfl
  apply iSup_le
  rintro ⟨j,l⟩
  exact le_iSup_of_le ⟨u j,l⟩ le_rfl

end Simultaneous
end Forest

/-- One ranked forest for a whole sequence of earlier events. Even
positions designate the requested roots. Repetitions are harmless
because taking a supremum ignores duplicate children. -/
theorem forest (F : ℕ → Value (Cond P X)) (early : ∀ k, Prior D (Set.Iio δ) (F k)) :
    ∃ (g : ℕ → Probability.Label δ) (r : ℕ → Value P) (E : ℕ → ℕ → Prop)
      (ρ : ℕ → I) (y : ℕ → Value (Cond P X)),
      (∀ i j, E i j → ρ j < ρ i) ∧
      (∀ i, y i = (BooleanTest.pull Cond.proj (r i) ⊔ source D (g i))ᶜ ⊓
        (⨆ j : {j // E i j}, y j.val)ᶜ) ∧
      (∀ k, y (k+k) = F k) := by
  have outputs := fun k => Forest.compile (early k)
  unfold Forest.Rep at outputs
  choose t ht using outputs
  obtain ⟨u,h,e⟩ := Forest.layout t
  refine ⟨Forest.gate t ∘ u,Forest.parameter t ∘ u,fun i j => Forest.edge t (u i) (u j),
    Forest.rank t ∘ u,Forest.val t ∘ u,fun i j => Forest.drop t _ _,?_,?_⟩
  · intro i
    simp only [Function.comp_apply]
    rw [Forest.truth t (u i),Forest.reindex t h]
  intro k
  rw [Function.comp_apply,e]
  exact ht k

end
end PaperII.HighRandom
