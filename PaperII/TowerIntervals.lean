import PaperII.TowerMoves

/-! # Restricting towers to intervals and reflecting uniform witnesses -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

variable {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
    {M : J → Model L}

omit [WellFoundedLT J] [Countable J] [OrderBot J] in
theorem Chain.restrict {X : Type} {o : Set X → Prop} {k : Knows X} {N : J → Set X}
    (h : Chain o k N) (s : Set J) (hs : s.OrdConnected) :
    Chain o k (fun j : s => N j.val) := by
  refine ⟨fun _ => h.good _,fun _ => h.count _,fun _ _ g => h.mono g,?_⟩
  intro i j r a b
  have e : (fun j : s => N j.val) '' Ico i j = N '' Ico i.val j.val := by
    ext
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.val,⟨m.1,m.2⟩,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨⟨x,hs.out i.property j.property ⟨m.1,m.2.le⟩⟩,⟨m.1,m.2⟩,rfl⟩
  rw [e]
  exact h.prior _ _ _ a b

omit [Countable J] [OrderBot J] in
theorem shorter (i j : J) :
    Ordinal.type (α := Ico i j) LT.lt < Ordinal.type (α := J) LT.lt := by
  have e := Ordinal.type_mono (show Ico i j ⊆ Iio j from fun _ m => m.2)
  rw [Ordinal.type_Iio_lt] at e
  exact e.trans_lt (Ordinal.typein_lt_type _ j)

def Respond (W : Run L) (T : MasterTest L) (B : Set (Stage θ)) (s : Family (Cell L))
    (m : Model L) :=
  B ∈ spans m → ∀ A ∈ spans m, Lower A → A ⊆ B →
    ∀ p ∈ plans m, ∃ q, Moves W T s A B p q

def Across (W : Run L) (T : MasterTest L) (B : Set (Stage θ))
    (ok : Model L → Prop) (K : Knows (Cell L)) :=
  ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
    (M : J → Model L), Chain ok K M → Respond W T B (range M) (M ⊥)

omit [OrderBot J] in
theorem tail_across (h : Across W T B ok K) (z : Chain ok K M) (i : J) :
    Respond W T B (M '' Ici i) (M i) := by
  have r := h _ (z.restrict (Ici i) ordConnected_Ici)
  have e : range (fun j : Ici i => M j.val) = M '' Ici i := by
    ext
    exact ⟨by rintro ⟨j,rfl⟩; exact ⟨_,j.property,rfl⟩,
      by rintro ⟨j,k,rfl⟩; exact ⟨⟨j,k⟩,rfl⟩⟩
  rw [e,Ici.coe_bot] at r
  exact r

def Pieces (W : Run L) (T : MasterTest L) (B : Set (Stage θ)) (M : J → Model L) :=
  ∀ i j : J, i < j → Respond W T B (M '' Ico i j) (M i)

theorem across_of_pieces (cond :
    ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
      (M : J → Model L), Chain ok K M → Pieces W T B M →
      Respond W T B (range M) (M ⊥)) : Across W T B ok K := by
  have induction_step (o : Ordinal.{0}) :
      ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J],
      Ordinal.type (α := J) LT.lt = o → ∀ M : J → Model L, Chain ok K M →
      Respond W T B (range M) (M ⊥) := by
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro J _ _ _ _ ho M z
      apply cond _ z
      intro i j g
      let _ : Fact (i < j) := ⟨g⟩
      have r := ih _ ((shorter i j).trans_eq ho) rfl _ (z.restrict (Ico i j) ordConnected_Ico)
      have e : range (fun k : Ico i j => M k.val) = M '' Ico i j := by
        ext
        exact ⟨by rintro ⟨k,rfl⟩; exact ⟨_,k.property,rfl⟩,
          by rintro ⟨k,l,rfl⟩; exact ⟨⟨k,l⟩,rfl⟩⟩
      rw [e,Ico.coe_bot] at r
      exact r
  exact fun _ _ _ _ _ _ z => induction_step _ rfl _ z

def Recall (W : Run L) (T : MasterTest L) (s : Family (Cell L)) (m : Model L) :=
  ∀ A ∈ spans m, ∀ B ∈ spans m, ∀ p ∈ plans m, (∃ q, Moves W T s A B p q) →
    ∃ q ∈ plans m, Agree A p q ∧ Moves W T s A B p q

theorem often_recall (W : Run L) (T : MasterTest L) (s : Family (Cell L)) :
    Often (Recall W T s) := by
  have u := visit (si (L := L)) fun A => visit (si (L := L)) fun B =>
    visit (pi (L := L)) fun p =>
      select plan (fun q => Agree A p q ∧ Moves W T s A B p q)
  refine u.mono ?_
  rintro m h A a B b p y ⟨q,l⟩
  apply h _ a _ b _ y
  refine ⟨paste A p q,(paste_agree _ _ _).symm,?_⟩
  intro r k x
  have e : paste A r (paste A p q) = paste A r q := by
    apply Plan.ext
    funext j
    by_cases w : j ∈ A <;> simp [paste,w]
  rw [e]
  exact l r k x

structure Frame (W : Run L) (T : MasterTest L) (D : Set (Stage θ))
    (ok : Model L → Prop) (K : Knows (Cell L)) : Prop where
  code : Coded W D
  down : Down W T
  closed : ∀ m, ok m → HighPath.Closed W (plans m) (groups m) (times m) (spans m)
  remember : ∀ m s, K s m → Recall W T s m
  alone : ∀ m, ok m → ∀ A ∈ spans m, ∀ B ∈ spans m, Lower A → Lower B → A ⊆ B → B ⊆ D →
    ∀ p ∈ plans m, ∃ q, Moves W T {m} A B p q
  step : ∀ i ∈ D, ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
      (M : J → Model L), Chain ok K M → i ∈ times (M ⊥) →
      ∀ p ∈ plans (M ⊥), ∃ q, Moves W T (range M) (Iio i) (Iic i) p q

theorem frame (c : Coded W D) (d : Down W T) (a : Individual W T D)
    (b : ∀ i ∈ D, Coordinate W T i) :
    ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧ Frame W T D ok K := by
  choose good rule o t k using fun i : D => b _ i.property
  let tag : D → Cell L := fun i => time i.val
  have inj : Function.Injective tag := fun _ _ h => Subtype.ext (time.inj h)
  let K' : Knows (Cell L) := fun s m =>
    Recall W T s m ∧ ∀ i : D, tag i ∈ m → rule i s m
  have rich := (closed W).and (a.and (visit inj o))
  have fine : Suitable K' := fun s h =>
    (often_recall W T s).and (visit inj (fun i => t i s h))
  refine ⟨_,K',rich,fine,c,d,fun _ g => g.1,fun _ _ g => g.1,fun _ g => g.2.1,?_⟩
  intro i l J _ _ _ _ M g e
  let j : D := ⟨i,l⟩
  have seen (n) : tag j ∈ M n := g.mono bot_le e
  exact k j M ⟨fun n => (g.good n).2.2 j (seen n),g.count,g.mono,
    fun p q r h l => (g.prior p q r h l).2 j (seen r)⟩

end
end PaperII.Towers
