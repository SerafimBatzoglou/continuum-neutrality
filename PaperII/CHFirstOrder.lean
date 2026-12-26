import PaperII.CHFirstNodes
/-! # Boolean mixtures of ground approximations

At a prefix condition a stem may or may not be legal. An illegal
stem denotes the empty condition. The obligation at a limit index
is specified separately, and no new obligation is introduced by
adding just a successor row. Arbitrary Boolean mixtures of these
labels give the actual next order with the original prefix projection.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section

variable {P : Type} [Preorder P] {a b c : O}

structure Task (P : Type) [Preorder P] (a b c : O) where
  cuts : Cuts a b c
  test : I → (I → Row c) → Value P
  local_test : ∀ δ f g, (∀ i ≤ δ, f i = g i) → test δ f = test δ g

abbrev Label (a b c : O) := Option (Stem a b c)

def refines (x y : Label a b c) : Prop :=
  ∀ t, y = some t → ∃ s, x = some s ∧ s ≤ t

namespace Task
variable (T : Task P a b c)

def active : Label a b c → Value P
  | none => ⊥
  | some s => ⨅ δ, ⨅ _ : δ ≤ s.top, ⨅ _ : Limit δ, T.test δ s.rows

theorem active_at (s : Stem a b c) (p : P) :
    (T.active (some s)).atCond p ↔ ∀ δ ≤ s.top, Limit δ → (T.test δ s.rows).atCond p := by
  simp only [active,Value.all_at]

def system : Mix.System P (Label a b c) where
  le x y := (T.active y)ᶜ ⊔ (T.active x ⊓ Value.const P (refines x y))
  top := none
  high _ _ := (Value.imp_at ..).mpr fun _ _ h => False.elim h
  refl _ _ := (Value.imp_at ..).mpr fun _ _ h => ⟨h,fun t e => ⟨t,e,le_rfl⟩⟩
  trans x y z _ h k := by
    apply (Value.imp_at ..).mpr
    intro q l az
    obtain ⟨ay,ry⟩ := (Value.imp_at ..).mp k q l az
    obtain ⟨ax,rx⟩ := (Value.imp_at ..).mp h q l ay
    refine ⟨ax,?_⟩
    change refines x z
    intro t e
    obtain ⟨u,v,g⟩ := (show refines y z from ry) t e
    obtain ⟨s,r,k⟩ := (show refines x y from rx) u v
    exact ⟨s,r,k.trans g⟩

theorem le_at (x y : Label a b c) (p : P) :
    (T.system.le x y).atCond p ↔
    ∀ q ≤ p, (T.active y).atCond q → (T.active x).atCond q ∧ refines x y :=
  Value.imp_at ..

theorem advance (x : Label a b c) (p : P) {X : Set c.ToType} (h : X.Countable) :
    ∃ q ≤ p, ∃ s : Stem a b c, (T.system.le (some s) x).atCond q ∧
      (T.active (some s)).atCond q ∧ X ⊆ s.node s.top := by
  by_cases l : ∃ q ≤ p, (T.active x).atCond q
  · obtain ⟨q,k,m⟩ := l
    cases x with
    | none => exact False.elim m
    | some t =>
      obtain ⟨s,st,_,sub,old,_⟩ := t.append T.cuts h
      have ok : (T.active (some s)).atCond q := by
        apply (T.active_at ..).mpr
        intro δ d lim
        have u := old δ d lim
        rw [T.local_test δ s.rows t.rows (fun i v => st.2 i (v.trans u))]
        exact (T.active_at ..).mp m δ u lim
      refine ⟨q,k,s,(T.le_at ..).mpr ?_,ok,sub⟩
      intro v g _
      exact ⟨Value.down _ g ok,fun r e => ⟨s,rfl,Option.some.inj e ▸ st⟩⟩
  obtain ⟨s,sub,top⟩ := Stem.start T.cuts h
  exact ⟨p,le_rfl,s,(T.le_at ..).mpr (fun q k m => (l ⟨q,k,m⟩).elim),
    (T.active_at ..).mpr (fun δ d lim => (top δ d lim).elim),sub⟩

def assigned (x : Label a b c) (i : I × ℕ) (y : c.ToType) : Prop :=
  ∃ s, x = some s ∧ i.1 ≤ s.top ∧ (s.rows i.1).list i.2 = y

def assignment : Mix.Assignment T.system (I × ℕ) c.ToType where
  bit x i y := T.active x ⊓ Value.const P (assigned x i y)
  single x i y z _ h k := by
    obtain ⟨s,rfl,_,e⟩ := (show assigned x i y from h.2)
    obtain ⟨t,g,_,d⟩ := (show assigned (some s) i z from k.2)
    cases Option.some.inj g
    exact e.symm.trans d
  down x z i y p l h := by
    obtain ⟨u,r⟩ := (T.le_at ..).mp l p le_rfl h.1
    obtain ⟨t,e,k,f⟩ := (show assigned x i y from h.2)
    obtain ⟨s,g,m⟩ := r t e
    exact ⟨u,s,g,k.trans m.1,by rw [m.2 _ k]; exact f⟩
  dense x y p := by
    obtain ⟨q,k,s,l,r,sub⟩ := T.advance x p (countable_singleton y)
    obtain ⟨n,w⟩ := sub (mem_singleton _)
    exact ⟨q,k,some s,(s.top,n),l,r,s,rfl,le_rfl,w⟩

theorem collapse {E : Type} (e : Mix.Coding T.system E) :
    @Moore.Iteration.Surjects _ e.order (Index ℵ₁) c.ToType := by
  have : Nonempty c.ToType := ⟨ToType.mk ⟨ω₁,T.cuts.mu⟩⟩
  have sz : #(I × ℕ) = #(Index ℵ₁) := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_nat,Branches.level_card,mk_ord_toType]
    exact mul_eq_left aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le aleph0_ne_zero
  obtain ⟨f⟩ := Cardinal.eq.mp sz
  let _ := e.order
  obtain ⟨g,k⟩ := T.assignment.flatten e
  refine ⟨fun i => g (f.symm i),fun p => ⟨fun i => (k p).1 _,fun i => (k p).2.1 _,?_⟩⟩
  intro y
  apply (Value.some_at ..).mpr
  intro q l
  obtain ⟨r,m,j,h⟩ := (Value.some_at ..).mp ((k p).2.2 y) q l
  exact ⟨r,m,f j,by simpa using h⟩

end Task

/-- A label name needs one partial value at each prefix condition. Counting
arbitrary subsets of the product would lose one cardinal exponent. -/
def record {X : Type} (n : Mix.Name P X) (p : P) : Option X :=
  if h : ∃ x, (n.val x).atCond p then some h.choose else none

theorem record_eq {X : Type} (n : Mix.Name P X) (p : P) (x : X) :
    record n p = some x ↔ (n.val x).atCond p := by
  rw [record]
  split
  next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec,fun m => n.single _ _ _ h.choose_spec m⟩
  next h => exact iff_of_false (by simp) (fun g => h ⟨_,g⟩)

theorem record_injective {X : Type} : Function.Injective (record (P := P) (X := X)) := by
  intro n m e
  have h : n.val = m.val := by
    funext x
    apply Value.ext
    intro p
    rw [← record_eq,← record_eq,e]
  cases n
  cases m
  cases h
  rfl

theorem many {κ : Long.K} {X Y : Type} (inf : ℵ₀ ≤ κ) (small : #X ≤ κ)
    (bound : #Y ≤ 2 ^ κ) : #(X → Y) ≤ 2 ^ κ := by
  rw [mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  apply (power_le_power_right bound).trans
  rw [← power_mul]
  exact power_le_power_left two_ne_zero (mul_le_of_le inf le_rfl small)

theorem row_size {κ : Long.K} (inf : ℵ₀ ≤ κ) : #(Row κ.ord) ≤ 2 ^ κ := by
  apply (mk_le_of_injective (f := fun r : Row κ.ord => (r.list,r.word)) ?_).trans
  · rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    apply mul_le_of_le (inf.trans (Cardinal.cantor κ).le)
    · exact many inf (mk_nat.le.trans inf)
        ((mk_ord_toType _).le.trans (Cardinal.cantor _).le)
    rw [word_card]
    exact power_le_power_left two_ne_zero inf
  rintro ⟨u,v⟩ ⟨w,z⟩ e
  cases e
  rfl

theorem stem_size {κ : Long.K} (inf : ℵ₁ ≤ κ) : #(Stem a b κ.ord) ≤ 2 ^ κ := by
  apply (mk_le_of_injective (f := fun s : Stem a b κ.ord => (s.top,s.rows)) ?_).trans
  · rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    have nat := aleph0_lt_aleph_one.le.trans inf
    have i := Branches.level_card.le.trans inf
    exact mul_le_of_le (nat.trans (Cardinal.cantor κ).le)
      (i.trans (Cardinal.cantor _).le) (many nat i (row_size nat))
  rintro ⟨u,v,_,_,_⟩ ⟨w,z,_,_,_⟩ e
  cases e
  rfl

theorem coding {κ : Long.K} {E : Type} (T : Task P a b κ.ord) (inf : ℵ₁ ≤ κ) (s : #P ≤ κ)
    (room : 2 ^ κ ≤ #E) : Nonempty (Mix.Coding T.system E) := by
  have nat := aleph0_lt_aleph_one.le.trans inf
  have big := nat.trans (Cardinal.cantor κ).le
  have sz : #(Option (Label a b κ.ord)) ≤ 2 ^ κ := by
    rw [Label,mk_option,mk_option]
    exact add_le_of_le big (add_le_of_le big (stem_size inf) (one_le_aleph0.trans big))
      (one_le_aleph0.trans big)
  have h : #(Mix.Name P (Label a b κ.ord)) ≤ #E :=
    (mk_le_of_injective record_injective).trans ((many nat s sz).trans room)
  obtain ⟨f⟩ := (le_def _ _).mp h
  have : Nonempty (Mix.Name P (Label a b κ.ord)) := ⟨Mix.Name.pure none⟩
  let g := Function.invFun f
  exact ⟨⟨fun e => e.elim (Mix.Name.pure T.system.top) g,rfl,
    fun n => ⟨some (f n),Function.leftInverse_invFun f.injective n⟩⟩⟩

theorem stage_order {θ : Long.K} {M : Long.K → Prop} (s : Source θ M) (i : Stage θ)
    (T : Task P (s.line i).a.ord (s.line i).b.ord (s.line i).c.ord)
    (small : #P < (s.line i).a) :
    ∃ e : Mix.Coding T.system (Aside.Labels s i),
      Law (inferInstance : Preorder P) e.order ∧
      @Moore.Iteration.Surjects _ e.order (Index ℵ₁) (Index (s.line i).c) := by
  have big := (Moore.Iteration.Ground.Prepared.of_inaccessible (s.large _ (s.line i).mc)).large
  obtain ⟨e⟩ := coding (E := Aside.Labels s i) T big.le
    (small.trans ((s.line i).ab.trans (s.line i).bc)).le (mk_ord_toType _).ge
  exact ⟨e,e.law,T.collapse e⟩

end
end PaperII.CHFirst
