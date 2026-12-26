import Moore.Quotient
import Moore.Stage

/-!
# Transport between the local quotient and a small stage

The small types enumerate available nodes, elements of the ambient level,
syntactic ladder labels, and allowed block labels. We assume the ordinal
interpretation of the pass predicate, and prove that the two finite
presentations give the same conditions and order after ignoring tests
with threshold at least the height of their own upper node.
-/

namespace Moore.Iteration
open Moore.Traces Set Ordinal Reading Successor
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {X Z J Y U : Type} [PartialOrder X] [OrderBot X]
  [Preorder Y] [Preorder U] {a b c : O} {hc : ω₁ < c} {K : Key}
  {F : Language A L W B} {i : O} {w : W} {P : Stage X Z J a b hc K}

/-- The identifications of the sorts in the prefix extension. They have
no requirements on compatibility, dense families or master conditions. -/
structure View (F : Language A L W B) (i : O) (w : W)
    (P : Stage X Z J a b hc K) (Y : Type) [Preorder Y] where
  node : X → Set A
  injective : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → node x = node y → x = y
  available : ∀ x, x ≠ ⊥ → Available F i w (node x)
  allNodes : ∀ z, Available F i w z → ∃ x, x ≠ ⊥ ∧ node x = z
  below : ∀ x y, x ≠ ⊥ → y ≠ ⊥ → (x < y ↔ F.Below (Order.succ i) (node x) (node y))
  height : ∀ x, x ≠ ⊥ → F.height (node x) = (P.ht x).toOrd.val
  item : Z ↪ A
  level : ∀ d, item d ∈ F.H (Order.succ i)
  allItems : ∀ d ∈ F.H (Order.succ i), ∃ t, item t = d
  contains : ∀ d x, x ≠ ⊥ → (item d ∈ node x ↔ d ∈ P.body x)
  label : J ↪ L
  named : ∀ t, F.named (Order.succ i) (label t)
  allLabels : ∀ l, F.named (Order.succ i) l → ∃ t, label t = l
  reads : ∀ t x y, x ≠ ⊥ → x < y →
    (F.read (Order.succ i) w (label t) (node y) (node x) ↔
      Pass (P.label t) a b hc (P.node x) (P.node y) (P.target y))
  block : Y → Option L
  allowed : ∀ y, F.allowed (Order.succ i) w (block y)
  allBlocks : ∀ d, F.allowed (Order.succ i) w d → ∃ y, block y = d
  order : ∀ y z, y ≤ z ↔
    F.block (Order.succ i) w (block y) ≤ F.block (Order.succ i) w (block z)

namespace View
variable (V : View F i w P Y)

def loc (x : X) : Option (Set A) := if x = ⊥ then none else some (V.node x)

theorem loc_inj : Function.Injective V.loc := by
  intro x y e
  by_cases hx : x = ⊥ <;> by_cases hy : y = ⊥ <;> simp [loc,hx,hy] at e ⊢
  exact V.injective x y hx hy e

def ns (d : Stage.Step X Z J) : Set (Set A) :=
  {z | ∃ x ∈ d.nodes, x ≠ ⊥ ∧ V.node x = z}

def ds (d : Stage.Step X Z J) : Set (Option (Set A) × A) :=
  {p | ∃ x ∈ d.nodes, ∃ t ∈ d.dec x, (V.loc x,V.item t) = p}

def ts (d : Stage.Step X Z J) : Set (Set A × O × L) :=
  {p | ∃ x ∈ d.nodes, x ≠ ⊥ ∧ ∃ t ∈ d.tests x, t.2 < P.ht x ∧
    (V.node x,t.2.toOrd.val,V.label t.1) = p}

theorem ds_fin (d : Stage.Step X Z J) : (V.ds d).Finite := by
  let fam (x : X) := (fun t => (V.loc x,V.item t)) '' (d.dec x : Set Z)
  have fin : (⋃ x ∈ (d.nodes : Set X), fam x).Finite :=
    d.nodes.finite_toSet.biUnion (fun x _ => (d.dec x).finite_toSet.image _)
  apply fin.subset
  rintro _ ⟨x,hx,t,ht,rfl⟩
  exact mem_iUnion₂.mpr ⟨x,hx,t,ht,rfl⟩

theorem ts_fin (d : Stage.Step X Z J) : (V.ts d).Finite := by
  let fam (x : X) :=
    (fun t : J × I => (V.node x,t.2.toOrd.val,V.label t.1)) '' (d.tests x : Set (J × I))
  have fin : (⋃ x ∈ (d.nodes : Set X), fam x).Finite :=
    d.nodes.finite_toSet.biUnion (fun x _ => (d.tests x).finite_toSet.image _)
  apply fin.subset
  rintro _ ⟨x,hx,_,t,ht,_,rfl⟩
  exact mem_iUnion₂.mpr ⟨x,hx,t,ht,rfl⟩

def code (d : Stage.Step X Z J) (b : Y) : Slice A L :=
  ⟨V.ns d,⟨V.ds d,V.ts d,V.block b,V.ds_fin d,V.ts_fin d⟩⟩

theorem trigger {x : X} (hx : x ≠ ⊥) {t : I} :
    t.toOrd.val < F.height (V.node x) ↔ t < P.ht x := by
  rw [V.height x hx]
  exact ToType.mk.symm.lt_iff_lt

theorem code_valid {d : Stage.Step X Z J} (hd : Successor.Valid P.frame d)
    (b : Y) : Local F i w (V.code d b) := by
  let j := Order.succ i
  have hc : F.Chain j (V.ns d) := by
    rintro _ ⟨x,hx,nx,rfl⟩ _ ⟨y,hy,ny,rfl⟩
    rcases hd.chain x hx y hy with h|h
    · rcases h.eq_or_lt with rfl|h
      · exact Or.inl rfl
      exact Or.inr (Or.inl ((V.below x y nx ny).mp h))
    · rcases h.eq_or_lt with rfl|h
      · exact Or.inl rfl
      exact Or.inr (Or.inr ((V.below y x ny nx).mp h))
  refine ⟨?_,?_,⟨?_,?_⟩,V.allowed b,hc,V.ds_fin d,(V.ts_fin d).image _,?_,?_,?_,?_⟩
  · apply (d.nodes.finite_toSet.image V.node).subset
    rintro _ ⟨x,hx,_,rfl⟩
    exact ⟨x,hx,rfl⟩
  · rintro _ ⟨x,_,nx,rfl⟩
    exact V.available _ nx
  · rintro x a ⟨y,_,t,_,e⟩
    rw [← (Prod.mk.inj e).2]; exact V.level _
  · rintro y a l ⟨x,_,_,t,_,_,e⟩
    obtain ⟨_,_,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact V.named _
  · rintro x a ⟨y,hy,t,_,e⟩
    have h := (Prod.mk.inj e).1
    by_cases ny : y = ⊥
    · simp [loc,ny] at h
    have eq : V.node y = x := by simpa [loc,ny] using h
    exact ⟨y,hy,ny,eq⟩
  · rintro x a ⟨y,hy,t,ht,e⟩ _ ⟨z,hz,nz,rfl⟩ earlier
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have lt : y < z := by
      by_cases ny : y = ⊥
      · rw [ny]; exact bot_lt_iff_ne_bot.mpr nz
      apply (V.below y z ny nz).mpr
      simpa [loc,ny,Traces.Frame.earlier] using earlier
    exact (V.contains _ _ nz).mpr (hd.contain y hy z hz lt ht)
  · rintro _ _ _ ⟨_,⟨x,hx,nx,t,_,lt,rfl⟩,e⟩
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact ⟨⟨x,hx,nx,rfl⟩,(V.trigger nx).mpr lt⟩
  · rintro _ _ _ ⟨_,⟨y,hy,ny,t,ht,_,rfl⟩,e⟩ _ ⟨x,hx,nx,rfl⟩ below trig
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    have lt := (V.below x y nx ny).mpr below
    exact (V.reads _ x y nx lt).mpr (hd.test x hx y hy lt nx t ht ((V.trigger nx).mp trig))

theorem code_ext {d e : Stage.Step X Z J} (h : Successor.Ext d e)
    {b b' : Y} (hb : b ≤ b') : Ext F i w (V.code d b) (V.code e b') := by
  refine ⟨?_,⟨?_,?_⟩,(V.order _ _).mp hb⟩
  · rintro _ ⟨x,hx,h'⟩
    exact ⟨x,h.nodes hx,h'⟩
  · rintro _ ⟨x,hx,t,ht,e⟩
    exact ⟨x,h.nodes hx,t,h.dec x hx ht,e⟩
  · rintro _ ⟨x,hx,nx,t,ht,h'⟩
    exact ⟨x,h.nodes hx,nx,t,h.tests x hx ht,h'⟩


/-- The input `old` contributes only inert tests. This lets the
decoding produce an actual extension of the given finite data. -/
structure Decoded (s : Slice A L) (d old : Stage.Step X Z J) : Prop where
  nodes : ∀ x, x ∈ d.nodes ↔ x = ⊥ ∨ V.node x ∈ s.nodes
  dec : ∀ x t, t ∈ d.dec x ↔ (V.loc x,V.item t) ∈ s.entry.dec
  noTest : d.tests ⊥ = ∅
  tests : ∀ x, x ≠ ⊥ → ∀ t : J × I, t ∈ d.tests x ↔
    (V.node x,t.2.toOrd.val,V.label t.1) ∈ s.entry.tests ∨
      (t ∈ old.tests x ∧ ¬ t.2 < P.ht x)

theorem decode {s : Slice A L} (hs : Local F i w s) (old : Stage.Step X Z J) :
    ∃ d, V.Decoded s d old := by
  let actual := {x | x ≠ ⊥ ∧ V.node x ∈ s.nodes}
  have fin : actual.Finite :=
    hs.finite.of_injOn (f := V.node) (fun _ h => h.2)
      (fun x hx y hy => V.injective x y hx.1 hy.1)
  let n := insert ⊥ fin.toFinset
  let ds (x) := {t | (V.loc x,V.item t) ∈ s.entry.dec}
  have fd (x) : (ds x).Finite :=
    s.entry.finiteDec.of_injOn (f := fun t => (V.loc x,V.item t)) (fun _ h => h)
      (fun _ _ _ _ h => V.item.injective (Prod.mk.inj h).2)
  let ts (x) := {t : J × I | (V.node x,t.2.toOrd.val,V.label t.1) ∈ s.entry.tests}
  have ft (x) : (ts x).Finite := by
    apply s.entry.finiteTests.of_injOn
      (f := fun t : J × I => (V.node x,t.2.toOrd.val,V.label t.1)) (fun _ h => h)
    intro v _ u _ e
    obtain ⟨_,ht,hl⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
    exact Prod.ext (V.label.injective hl) (ToType.mk.symm.injective (Subtype.ext ht))
  let tests (x) := if x = ⊥ then ∅ else
    (ft x).toFinset ∪ (old.tests x).filter (fun t => ¬ t.2 < P.ht x)
  refine ⟨⟨n,fun x => (fd x).toFinset,tests⟩,?_,?_,?_,?_⟩
  · intro x
    by_cases h : x = ⊥ <;> simp [n,h,actual]
  · exact fun x t => (fd x).mem_toFinset
  · exact ite_eq_left rfl
  · intro x hx t
    simp [tests,ts,hx]

theorem decoded_valid {s : Slice A L} (hs : Local F i w s) {d old : Stage.Step X Z J}
    (hd : V.Decoded s d old) : Successor.Valid P.frame d := by
  have hn {x : X} (h : x ∈ d.nodes) (nx : x ≠ ⊥) := ((hd.nodes x).mp h).resolve_left nx
  have check := hs.checks.2
  refine ⟨(hd.nodes _).mpr (Or.inl rfl),hd.noTest,?_,?_,?_⟩
  · intro x hx y hy
    by_cases nx : x = ⊥
    · exact Or.inl (nx.trans_le bot_le)
    by_cases ny : y = ⊥
    · exact Or.inr (ny.trans_le bot_le)
    rcases check.chain (hn hx nx) (hn hy ny) with he|he|he
    · exact Or.inl (V.injective _ _ nx ny he).le
    · exact Or.inl ((V.below _ _ nx ny).mpr he).le
    exact Or.inr ((V.below _ _ ny nx).mpr he).le
  · intro x _ y hy hxy z hz
    have ny := ne_bot_of_gt hxy
    apply (V.contains _ y ny).mp
    apply check.decor ((hd.dec x z).mp hz) (hn hy ny)
    by_cases nx : x = ⊥
    · simp [loc,nx,Traces.Frame.earlier]
    simpa [loc,nx,Traces.Frame.earlier] using (V.below _ _ nx ny).mp hxy
  · intro x hx y hy hxy nx t ht
    have ny := ne_bot_of_gt hxy
    intro htx
    have hty := htx.trans (P.inc hxy)
    have htest := ((hd.tests _ ny _).mp ht).resolve_right (fun h => h.2 hty)
    apply (V.reads _ _ _ nx hxy).mp
    exact check.passes (t := t.2.toOrd.val) ⟨_,htest,rfl⟩ (hn hx nx)
      ((V.below _ _ nx ny).mp hxy) ((V.trigger nx).mpr htx)


theorem decoded_code {s : Slice A L} (hs : Local F i w s) {d old : Stage.Step X Z J}
    (hd : V.Decoded s d old) {b : Y} (hb : V.block b = s.entry.block) :
    V.code d b = s := by
  have check := hs.checks.2
  have nodes : V.ns d = s.nodes := by
    ext z
    constructor
    · rintro ⟨x,hx,nx,rfl⟩
      exact ((hd.nodes _).mp hx).resolve_left nx
    · intro hz
      obtain ⟨x,nx,rfl⟩ := V.allNodes _ (hs.seen _ hz)
      exact ⟨x,(hd.nodes _).mpr (Or.inr hz),nx,rfl⟩
  have dec : V.ds d = s.entry.dec := by
    ext p
    constructor
    · rintro ⟨x,_,t,ht,rfl⟩
      exact (hd.dec _ _).mp ht
    · rcases p with ⟨z,a⟩
      intro h
      obtain ⟨t,rfl⟩ := V.allItems _ (hs.typed.1 _ _ h)
      have hx : ∃ x ∈ d.nodes, V.loc x = z := by
        cases z with
        | none => exact ⟨⊥,(hd.nodes _).mpr (Or.inl rfl),by simp [loc]⟩
        | some y =>
          have hy := check.anchored h
          obtain ⟨x,nx,rfl⟩ := V.allNodes _ (hs.seen _ hy)
          exact ⟨x,(hd.nodes _).mpr (Or.inr hy),by simp [loc,nx]⟩
      obtain ⟨x,hx,hxz⟩ := hx
      exact ⟨x,hx,t,(hd.dec _ _).mpr (by rw [hxz]; exact h),by rw [hxz]⟩
  have tests : V.ts d = s.entry.tests := by
    ext p
    constructor
    · rintro ⟨x,_,nx,t,ht,lt,rfl⟩
      exact ((hd.tests x nx t).mp ht).resolve_right (fun h => h.2 lt)
    · rcases p with ⟨y,k,l⟩
      intro h
      obtain ⟨j,rfl⟩ := V.allLabels _ (hs.typed.2 _ _ _ h)
      have cin : (y,k,F.read (Order.succ i) w (V.label j) y) ∈
          (evalAt F (Order.succ i) w s.entry).tests := ⟨_,h,rfl⟩
      obtain ⟨hy,hk⟩ := check.tested cin
      obtain ⟨x,nx,rfl⟩ := V.allNodes _ (hs.seen _ hy)
      have lt : k < ω₁ := hk.trans_eq (V.height x nx) |>.trans (P.ht x).toOrd.property
      let t : I := ToType.mk ⟨k,lt⟩
      have te : t.toOrd.val = k := by simp [t,ToType.toOrd]
      have ht : (j,t) ∈ d.tests x := by
        apply (hd.tests _ nx _).mpr
        exact Or.inl (by simpa only [te] using h)
      exact ⟨x,(hd.nodes _).mpr (Or.inr hy),nx,(j,t),ht,(V.trigger nx).mp
        (te.trans_lt hk),by simp [te]⟩
  unfold code
  cases s with
  | mk ns entry =>
    cases entry
    simp only at nodes dec tests hb
    cases nodes; cases dec; cases tests; cases hb; rfl

theorem decoded_ext {s : Slice A L} {d old : Stage.Step X Z J}
    (hd : V.Decoded s d old) {b : Y} (h : Ext F i w s (V.code old b))
    (ho : Successor.Valid P.frame old) : Successor.Ext d old := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply (hd.nodes _).mpr
    by_cases nx : x = ⊥
    · exact Or.inl nx
    exact Or.inr (h.1 ⟨x,hx,nx,rfl⟩)
  · intro x hx t ht
    exact (hd.dec _ _).mpr (h.2.1.1 ⟨x,hx,t,ht,rfl⟩)
  · intro x hx t ht
    by_cases nx : x = ⊥
    · simp [nx,ho.noTest] at ht
    apply (hd.tests _ nx _).mpr
    by_cases lt : t.2 < P.ht x
    · exact Or.inl (h.2.1.2 ⟨x,hx,nx,t,ht,lt,rfl⟩)
    exact Or.inr ⟨ht,lt⟩

theorem represents {s : Slice A L} (hs : Local F i w s) :
    ∃ d b, Successor.Valid P.frame d ∧ V.code d b = s := by
  obtain ⟨b,hb⟩ := V.allBlocks _ hs.checks.1
  obtain ⟨d,hd⟩ := V.decode hs ⟨∅,fun _ => ∅,fun _ => ∅⟩
  exact ⟨d,b,V.decoded_valid hs hd,V.decoded_code hs hd hb⟩

theorem represents_ext {s : Slice A L} (hs : Local F i w s) {d : Stage.Step X Z J} {b : Y}
    (h : Ext F i w s (V.code d b)) (hd : Successor.Valid P.frame d) :
    ∃ e c, Successor.Valid P.frame e ∧ Successor.Ext e d ∧ c ≤ b ∧ V.code e c = s := by
  obtain ⟨c,hc⟩ := V.allBlocks _ hs.checks.1
  obtain ⟨e,he⟩ := V.decode hs d
  refine ⟨e,c,V.decoded_valid hs he,V.decoded_ext he h hd,?_,V.decoded_code hs he hc⟩
  rw [V.order,hc]
  exact h.2.2

end View
end
end Moore.Iteration





