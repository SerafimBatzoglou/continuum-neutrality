import PaperII.CHFirstOrder
import PaperII.CHFirstCodes
import Neutral.LineScan
/-! # The actual local obligations for the first CH order

C is a total Boolean ladder system. On the event that the input is
valid we choose C by the ordinary table decoder. A successful row
records the presentation of the key below its own μ-height and the
reversed-prefix requirements against that same presentation. One
condition on the earlier order may decide the entire four ladders.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.ListStep.Prefix Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section

variable {P : Type} [Preorder P] {a b c : O}

structure Input (P : Type) [Preorder P] where
  ladders : Moore.Iteration.Table P
  good : Moore.Iteration.Ladder ladders
  key : I → Value P

namespace Input
open Moore.PsiBool (Local point point_lt point_index comparisons)
variable (D : Input P) {p q : P} {g : Key}

def Knows (D : Input P) (p : P) (d : I) (g : Key) : Prop :=
  ∀ i < d, Local p (D.key i) (i ∈ g)

def Fixed (D : Input P) (p : P) (d : O) (C : LadderTable) : Prop :=
  LadderAt C d ∧ ∀ n : ℕ, ∀ x : O, Local p (comparisons D.ladders d n x) (C d n < x)

def Locked (D : Input P) (p : P) (a b : O) {c : O} (Y : Set c.ToType)
    (C : LadderTable) : Prop :=
  D.Fixed p (otp Y ω₁) C ∧ D.Fixed p (otp Y a) C ∧ D.Fixed p (otp Y b) C ∧ D.Fixed p (otp Y c) C

theorem decide_key (t : Total P) (p : P) (d : I) :
    ∃ q ≤ p, ∃ g, D.Knows q d g := by
  have : Countable (Iio d) := (Branches.initial_countable d).to_subtype
  let H (i : Iio d) := {p | (D.key i.val).atCond p ∨ (D.key i.val)ᶜ.atCond p}
  have dense (i) : Dense (H i) := fun p => (D.key i.val).casesAt p
  obtain ⟨q,l,h⟩ := together t H dense p
  refine ⟨q,l,{i | (D.key i).atCond q},fun i hi u k => ?_⟩
  obtain ⟨r,hr,v⟩ := h ⟨i,hi⟩
  rcases hr with m|m
  · exact iff_of_true (Value.down _ (k.trans v) m) (Value.down _ v m)
  exact iff_of_false (m u (k.trans v)) (m q v)

theorem decide_ladder (t : Total P) (p : P) {d : O} (hd : d < ω₁)
    (hl : Order.IsSuccLimit d) :
    ∃ q ≤ p, ∃ f : ℕ → O, StrictMono f ∧ (∀ n, f n < d) ∧
      (∀ γ < d, ∃ n, γ ≤ f n) ∧
      ∀ n : ℕ, ∀ x : O, Local q (comparisons D.ladders d n x) (f n < x) := by
  let δ := PsiBool.index hd
  have eq : point δ = d := point_index hd
  have l : Order.IsSuccLimit (point δ) := eq.symm ▸ hl
  let H (n : ℕ) := {p | ∃ i, (D.ladders (δ,n,i)).atCond p}
  have ds (n : ℕ) : Dense (H n) := fun p =>
    (Value.some_at ..).mp ((D.good δ l p).1 n) p le_rfl
  obtain ⟨q,k,h⟩ := together t H ds p
  have ex (n : ℕ) : ∃ i, (D.ladders (δ,n,i)).atCond q := by
    obtain ⟨r,⟨x,z⟩,e⟩ := h n
    exact ⟨x,Value.down _ e z⟩
  choose f e using ex
  refine ⟨q,k,point ∘ f,fun i j ij => (PsiBool.points ..).mpr
    ((D.good δ l q).2.2.2.1 i j ij _ _ (e i) (e j)),?_,?_,?_⟩
  · exact fun n => ((PsiBool.points ..).mpr ((D.good δ l q).2.2.1 _ _ (e n))).trans_eq eq
  · intro γ hγ
    let j := PsiBool.index (hγ.trans hd)
    have je : point j = γ := point_index _
    have lt : j < δ := (PsiBool.points ..).mp (je.trans_lt (hγ.trans_eq eq.symm))
    obtain ⟨r,m,n,u⟩ := (Value.some_at ..).mp ((D.good δ l q).2.2.2.2 _ lt) q le_rfl
    obtain ⟨s,z,y,v⟩ := (Value.some_at ..).mp u r le_rfl
    have a := (D.good δ l s).2.1 n _ _ (Value.down _ (z.trans m) (e n)) v
    refine ⟨n,?_⟩
    rw [Function.comp_apply,a,← je]
    exact le_of_not_gt (fun w => y.property.not_gt ((PsiBool.points ..).mp w))
  exact fun n x => PsiBool.compare_at D.good hd hl (e n) x

variable {D} {d : O} {C : LadderTable} {Y : Set c.ToType}

theorem Knows.down {i : I} (h : D.Knows p i g) (l : q ≤ p) : D.Knows q i g :=
  fun j k => (h j k).down l

theorem Fixed.down (h : D.Fixed p d C) (l : q ≤ p) : D.Fixed q d C :=
  ⟨h.1,fun n x => (h.2 n x).down l⟩

theorem Locked.down (h : D.Locked p a b Y C) (l : q ≤ p) : D.Locked q a b Y C :=
  ⟨h.1.down l,h.2.1.down l,h.2.2.1.down l,h.2.2.2.down l⟩

variable (D)

def Done (D : Input P) (a b : O) {c : O} (δ : I) (r : I → Row c) (p : P) : Prop :=
  ∃ C g, D.Locked p a b (r δ).node C ∧ D.Knows p (ACode.cut (r δ).node) g ∧
    ALM.presents (r δ).word g (ACode.cut (r δ).node) ∧
    ∃ t < δ, ∀ j < δ, t < j → ACode.Pass C a b (r j).node (r δ).node (r δ).word

theorem done_down {δ : I} {r : I → Row c} (h : D.Done a b δ r p) (l : q ≤ p) :
    D.Done a b δ r q := by
  obtain ⟨C,g,u,v,w,e⟩ := h
  exact ⟨C,g,u.down l,v.down l,w,e⟩

def task (K : Cuts a b c) : Task P a b c where
  cuts := K
  test δ r := Value.close (D.Done a b δ r)
  local_test δ f g h := by
    have eq : D.Done a b δ f = D.Done a b δ g := by
      funext p
      simp only [Done,h δ le_rfl]
      apply propext
      apply exists_congr
      intro C
      apply exists_congr
      intro z
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        exists_congr fun t => and_congr_right fun _ => forall_congr' fun j =>
          forall_congr' fun hj => ?_
      rw [h j hj.le]
    rw [eq]


/-- Every stem has a countable set of tests. Refine the prefix once to
get actual ground data for all of them. -/
theorem decide_stem (K : Cuts a b c) (t : Total P) {s : Stem a b c}
    (m : ((D.task K).active (some s)).atCond p) :
    ∃ q ≤ p, ∀ δ ≤ s.top, Limit δ → D.Done a b δ s.rows q := by
  let T := {δ | δ ≤ s.top ∧ Limit δ}
  have sm : T.Countable := ((Branches.initial_countable s.top).insert s.top).mono
    fun _ h => (eq_or_lt_of_le h.1).imp_right id
  have : Countable T := sm.to_subtype
  let H (i : T) := {r : P | ¬Compatible p r ∨ D.Done a b i.val s.rows r}
  have ds (i : T) : Dense (H i) := by
    intro r
    by_cases e : Compatible p r
    · obtain ⟨u,k,l⟩ := e
      obtain ⟨v,j,h⟩ := ((D.task K).active_at s p).mp m i.val i.property.1 i.property.2 u k
      exact ⟨v,j.trans l,Or.inr h⟩
    exact ⟨r,le_rfl,Or.inl e⟩
  obtain ⟨q,l,h⟩ := together t H ds p
  refine ⟨q,l,fun δ b g => ?_⟩
  obtain ⟨r,k,v⟩ := h ⟨δ,b,g⟩
  exact D.done_down (k.resolve_left (not_not.mpr ⟨q,l,v⟩)) v

def readInput [Nonempty P] {θ : Long.K}
    (u : Option ACode.U → SmallName θ P) : Input P where
  ladders := (PsiBool.schedule_ladder (PsiBool.tableOf
    (SmallName.interpretation ∘ u))).choose
  good := (PsiBool.schedule_ladder (PsiBool.tableOf
    (SmallName.interpretation ∘ u))).choose_spec.1
  key i := PsiBool.wordOf (SmallName.interpretation ∘ u) i.toOrd.val

theorem readInput_spec [Nonempty P] {θ : Long.K} (u : Option ACode.U → SmallName θ P) :
    let t := PsiBool.tableOf (SmallName.interpretation ∘ u)
    ∀ p, (PsiBool.admissible (PsiBool.tab t)).atCond p →
      ∀ d n x : O, d < ω₁ → n < ω → x < ω₁ →
        PsiBool.Stable p (t d n x) (comparisons (readInput u).ladders d n x) := by
  intro t p h
  exact PsiBool.comparisons_stable h ((PsiBool.schedule_ladder t).choose_spec.2 p h)

end Input
end
end PaperII.CHFirst
