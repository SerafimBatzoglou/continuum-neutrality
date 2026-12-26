import Moore.PsiLookup

/-!
# A ground Boolean verification of the closed sentence Ψ

The only decoder hypothesis is dense availability of graph names on
ground ordinals satisfying the filtration, tail comparison and path
conditions. All ranks, arithmetic, lookup tables, numeral orientations,
codes in H and tests on arbitrary set-valued inputs are handled here.
-/
namespace Moore.PsiBool
noncomputable section
open scoped Flypitch bSet Classical
open Cardinal Ordinal
open Continuum (Value)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Value (all_at some_at imp_at inf_at)
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (closed env continuumEq)
open Moore.Syntax.Decoder (U E Free slot)
open Moore.Iteration (Outcome SecondUncountable)

variable {P : Type} [Preorder P] {θ τ : Cardinal.{0}} {p : P}

abbrev Table (P : Type) [Preorder P] := O → O → O → Value P
abbrev Word (P : Type) [Preorder P] := O → Value P

def tab (t : Table P) : Grid P
  | [d,n,x] => t d n x
  | _ => ⊥

def unary (r : Word P) : Grid P
  | [n] => r n
  | _ => ⊥

/-- Quantifiers in the four laws are bounded by c, ω₁ or ω.
Only d,x below ω₁ and n below ω are used from t, only n below ω
from r. Values elsewhere are immaterial. -/
def Supply (P : Type) [Preorder P] (θ : Cardinal.{0}) : Prop :=
  ∀ (t : Table P) (r : Word P) (p : P), (admissible (tab t)).atCond p →
    ∃ q ≤ p, ∃ a b c : O, ω₁ < a ∧ a < b ∧ b < c ∧ c < θ.ord ∧
      ∃ (key : Word P) (w : Data P),
        let g := data (tab t) (unary r) (unary key) w
        (filtration g a b c).atCond q ∧ (limits g a b c).atCond q ∧
        (main g).atCond q ∧ (sides g).atCond q

theorem tests_at (a b c : O) (ha : ω₁ < a) (hb : a < b) (hc : b < c)
    (T W K : Grid P) (w : Data P)
    (f : (filtration (data T W K w) a b c).atCond p)
    (l : (limits (data T W K w) a b c).atCond p)
    (m : (main (data T W K w)).atCond p)
    (s : (sides (data T W K w)).atCond p) :
    (eval (data T W K w) (values a b c)
      (Syntax.Decoder.tests Bounded.LookupCode.check)).atCond p := by
  obtain ⟨arith,ranks⟩ := static_top (v := values a b c) (data_static T W K w) rfl rfl
  rw [Syntax.Decoder.tests,eval,arith,top_inf_eq,eval,ranks,top_inf_eq,eval,linked_eq,
    linked_top,top_inf_eq,eval,Bounded.reading,eval,Bounded.valid,eval,filtration_eq,
    limits_eq,Bounded.Path.check,eval,main_eq,oriented_eq]
  exact ⟨⟨⟨trivial,trivial,trivial,ha,hb,hc⟩,f,l⟩,m,sides_oriented _ _ s⟩

variable [Nonempty P]

def tableOf (u : Option U → Obj P) : Table P :=
  fun d n x => trace (u (some 0)) [d,n,x]

def wordOf (u : Option U → Obj P) : Word P :=
  fun n => trace (u (some 1)) [n]

def replace (u : Option U → Obj P) : Option U → Obj P :=
  Matrix.add (fun i => u (some i)) (ground P ω)

def answers (a b c : O) (g : Data P) (j : E) : Obj P :=
  if j.val < 5 then ground P (values a b c j.val)
  else write (Order.succ c) (arity j.val) (g j.val)

theorem bounded {a b c : O} (m : ω₁ ≤ c) (a' : a ≤ c) (b' : b ≤ c)
    (i : ℕ) (h : base i) : values a b c i < Order.succ c := by
  apply Order.lt_succ_iff.mpr
  simp only [base,decide_eq_true_eq] at h
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact m
  · exact Syntax.small_omega.le.trans m
  · exact le_rfl
  · exact a'
  · exact b'

theorem answers_small (s : SecondUncountable P θ) {a b c : O} (m : ω₁ ≤ c)
    (a' : a ≤ c) (b' : b ≤ c) (t : c < θ.ord) (g : Data P) (p : P) :
    (admitted (answers a b c g)).atCond p := by
  let κ := max (ℵ₁ : Cardinal.{0}) (Order.succ c).card
  have inf : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans (le_max_left ..)
  have lt : κ < θ := max_lt s.larger (lt_ord.mp
    ((isSuccLimit_ord (aleph0_lt_aleph_one.trans s.larger).le).succ_lt t))
  apply (all_at ..).mpr
  intro i
  apply inside_of_packed s inf lt
  unfold answers
  split
  · next h =>
      exact Packed.ground_packed inf _
        ((Ordinal.card_le_card (bounded m a' b' _ (decide_eq_true h)).le).trans (le_max_right ..))
  · exact write_packed inf (le_max_right ..) _ _

theorem sync {a b c : O} (m : ω₁ ≤ c) (a' : a ≤ c) (b' : b ≤ c)
    (u : Option U → Obj P) (K : Grid P) (w : Data P) :
    let g := data (tab (tableOf u)) (unary (wordOf u)) K w
    Sync (Order.succ c) base (values a b c) g (env (replace u) (answers a b c g) ∘ slot) := by
  refine ⟨?_,bounded m a' b',?_⟩
  · intro i h
    simp only [base,decide_eq_true_eq] at h
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro i hi li x xs len small
    by_cases eq : i = 5
    · subst i
      change xs.length = 2 at len
      obtain ⟨y,z,rfl⟩ := List.length_eq_two.mp len
      rfl
    by_cases ne : i = 6
    · subst i
      change xs.length = 0 at len
      obtain rfl := List.length_eq_zero_iff.mp len
      rfl
    have nz : i ≠ 0 := by omega
    have no : i ≠ 1 := by omega
    simp only [Function.comp_apply,Syntax.Decoder.slot,ite_eq_right nz,ite_eq_right no,ite_eq_right eq,ite_eq_right ne,
      env,Sum.elim_inr,answers,Nat.mod_eq_of_lt li,ite_eq_right (not_lt.mpr hi)]
    exact trace_write _ len small

def checked := Bounded.guard.imp (Syntax.Decoder.tests Bounded.LookupCode.check)

theorem checked_typed : typed base checked := by
  rw [checked,typed,guard_typed,tests_typed]
  rfl

theorem answer_matrix (o : Outcome P θ τ) (u : Option U → Obj P)
    (hu : (admitted u).atCond p) (K : Grid P) (w : Data P) {a b c : O}
    (m : ω₁ ≤ c) (a' : a ≤ c) (b' : b ≤ c)
    (h : (eval (data (tab (tableOf u)) (unary (wordOf u)) K w)
      (values a b c) checked).atCond p) :
    let g := data (tab (tableOf u)) (unary (wordOf u)) K w
    (truth Syntax.psi.matrix (env u (answers a b c g))).atCond p := by
  let g := data (tab (tableOf u)) (unary (wordOf u)) K w
  let e := answers a b c g
  change (truth ((Matrix.omega (Sum.inr (Sum.inl none) : Free)).imp
    (checked.compile Syntax.Decoder.slot)) (env u e)).atCond p
  rw [truth_imp,imp_at]
  intro q l omega
  have eq : (u none =ᴮ ground P ω).atCond q :=
    omega_eq o (env u e) (.inr (.inl none)) (Value.down _ l ((all_at ..).mp hu none)) omega
  have ok : (truth (checked.compile Syntax.Decoder.slot) (env (replace u) e)).atCond q := by
    rw [compile checked_typed (sync m a' b' u K w)]
    exact Value.down _ l h
  apply truth_subst _ ok
  intro j
  rcases j with _|((_|j)|j)
  · exact eq_refl _ _
  · exact eq_flip eq
  · exact eq_refl _ _
  · exact eq_refl _ _

/-- Local solution of the existential block at arbitrary inputs, with
all the witnesses proved to be in the interpreted H(ω₂). -/
theorem dense (o : Outcome P θ τ) (s : Supply P θ) (u : Option U → Obj P)
    (p : P) (hu : (admitted u).atCond p) :
    ∃ q ≤ p, ∃ e : E → Obj P, (admitted e).atCond q ∧
      (truth Syntax.psi.matrix (env u e)).atCond q := by
  obtain ⟨r,k,d|d⟩ := (admissible (tab (tableOf u))).casesAt p
  · obtain ⟨q,j,a,b,c,ha,hb,hc,t,key,w,f,l,m,x⟩ := s (tableOf u) (wordOf u) r d
    let K := unary key
    let T := tab (tableOf u)
    let W := unary (wordOf u)
    let g := data T W K w
    have ac := (hb.trans hc).le
    have mu := ha.le.trans ac
    refine ⟨q,j.trans k,answers a b c g,answers_small o.second mu ac hc.le t g q,
      answer_matrix o u (Value.down _ (j.trans k) hu) K w mu ac hc.le ?_⟩
    rw [checked,eval,imp_at]
    exact fun _ z _ => Value.down _ z (tests_at _ _ _ ha hb hc T W K w f l m x)
  · let K : Grid P := fun _ => ⊥
    let w : Data P := fun _ => K
    let g := data (tab (tableOf u)) (unary (wordOf u)) K w
    have t : ω₁ < θ.ord := by rw [← ord_aleph]; exact ord_lt_ord.mpr o.second.larger
    refine ⟨r,k,answers ω₁ ω₁ ω₁ g,answers_small o.second le_rfl le_rfl le_rfl t g r,
      answer_matrix o u (Value.down _ k hu) K w le_rfl le_rfl le_rfl ?_⟩
    rw [checked,eval,guard_eq,imp_at]
    exact fun q z e => (d q z e).elim

theorem sentence_top (o : Outcome P θ τ) (s : Supply P θ) :
    sentence P Syntax.psi = ⊤ := by
  apply top_unique
  intro p _
  exact (all_at ..).mpr fun u => (imp_at ..).mpr fun q _ hu => (some_at ..).mpr
    fun r l => dense o s u r (Value.down _ l hu)

/-- The actual closed membership-language formula in the Boolean universe.
Neither a ccc hypothesis nor a generic filter in the ground is required. -/
theorem closed_psi (o : Outcome P θ τ) (s : Supply P θ) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.psi) = ⊤ :=
  (closed_eq o Syntax.psi).trans (sentence_top o s)

theorem closed_psi_and_large (o : Outcome P θ τ) (lt : θ < τ) (s : Supply P θ) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value P)) (atMost 2) = ⊥ ∧
    continuumEq P τ = ⊤ :=
  ⟨closed_psi o s,large o lt,continuum o⟩

open Fol in
theorem no_bound (o : Outcome P θ τ) (lt : θ < τ) (s : Supply P θ) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed Syntax.psi) (atMost 2) : Fol.sentence L_ZFC)) := by
  intro pr
  let p : P := Classical.choice inferInstance
  have a : forcedAt p (closed Syntax.psi) :=
    Value.le_cone.mpr (by rw [closed_psi o s]; trivial)
  have b := Value.le_cone.mp (modus pr a)
  rw [large o lt] at b
  exact b


end
end Moore.PsiBool
