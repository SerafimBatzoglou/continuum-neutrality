import Moore.PsiBoolean

/-!
# Locality of the decoder

Checking arbitrary ground ordinals in a formula never asks the input
table for anything but countable-ordinal, natural, countable-ordinal
triples. The word is read only on the naturals. This permits replacing
a conditionally valid input by a total name in the iteration catalogue.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at inf_at)
open scoped Classical

variable {P : Type} [Preorder P]

def Stable (p : P) (x y : Value P) : Prop :=
  ∀ q ≤ p, x.atCond q ↔ y.atCond q

namespace Stable
variable {p : P} {x y a b : Value P}

theorem refl (p : P) (x : Value P) : Stable p x x := fun _ _ => Iff.rfl

theorem neg (h : Stable p x y) : Stable p xᶜ yᶜ := by
  intro q l
  exact ⟨fun d r k v => d r k ((h r (k.trans l)).mpr v),
    fun d r k v => d r k ((h r (k.trans l)).mp v)⟩

theorem and (h : Stable p x y) (u : Stable p a b) : Stable p (x ⊓ a) (y ⊓ b) :=
  fun q l => and_congr (h q l) (u q l)

theorem or (h : Stable p x y) (u : Stable p a b) : Stable p (x ⊔ a) (y ⊔ b) := by
  intro q l
  constructor
  · intro d r k
    obtain ⟨s,m,z⟩ := d r k
    have f := m.trans (k.trans l)
    exact ⟨s,m,(or_congr (h s f) (u s f)).mp z⟩
  · intro d r k
    obtain ⟨s,m,z⟩ := d r k
    have f := m.trans (k.trans l)
    exact ⟨s,m,(or_congr (h s f) (u s f)).mpr z⟩

theorem ex {I : Type} {f g : I → Value P} (h : ∀ i, Stable p (f i) (g i)) :
    Stable p (⨆ i, f i) (⨆ i, g i) := by
  intro q l
  rw [some_at,some_at]
  constructor
  · intro d r k
    obtain ⟨s,m,i,z⟩ := d r k
    exact ⟨s,m,i,(h i s (m.trans (k.trans l))).mp z⟩
  · intro d r k
    obtain ⟨s,m,i,z⟩ := d r k
    exact ⟨s,m,i,(h i s (m.trans (k.trans l))).mpr z⟩

theorem all {I : Type} {f g : I → Value P} (h : ∀ i, Stable p (f i) (g i)) :
    Stable p (⨅ i, f i) (⨅ i, g i) := by
  intro q l
  rw [all_at,all_at]
  exact forall_congr' fun i => h i _ l

end Stable

def shape (d : ℕ → ℕ) : ℕ → ℕ → List ℕ → Bool
  | 5,i,[j,k] => decide (d i = 0 ∧ d j = 1 ∧ d k = 0)
  | 6,i,[] => decide (d i = 1)
  | r,_,_ => decide (r ≠ 5 ∧ r ≠ 6)

def scopedInput (d : ℕ → ℕ) : Bounded.Test → Bool
  | .ordinal _ | .eq _ _ | .lt _ _ => true
  | .has r i js => shape d r i js
  | .neg t => scopedInput d t
  | .and t u | .or t u | .imp t u | .iff t u => scopedInput d t && scopedInput d u
  | .all a i t | .ex a i t => decide (50 ≤ i) && scopedInput (Function.update d i a) t

structure Sizes (d : ℕ → ℕ) (v : Vals) : Prop where
  first : v 0 = ω₁
  nat : v 1 = ω
  muBound : ∀ i, d i = 0 → v i < ω₁
  natBound : ∀ i, d i = 1 → v i < ω

theorem Sizes.push {d : ℕ → ℕ} {v : Vals} (h : Sizes d v) {i : ℕ} (hi : 50 ≤ i)
    {a : ℕ} (x : (v a).ToType) :
    Sizes (Function.update d i a) (Function.update v i (grd _ x)) where
  first := by simp [show (0 : ℕ) ≠ i by omega,h.first]
  nat := by simp [show (1 : ℕ) ≠ i by omega,h.nat]
  muBound j hj := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self] at hj ⊢
      subst a
      exact x.toOrd.property.trans_eq h.first
    · simp [eq] at hj
      simpa [eq] using h.muBound j hj
  natBound j hj := by
    by_cases eq : j = i
    · subst j
      rw [Function.update_self] at hj ⊢
      subst a
      exact x.toOrd.property.trans_eq h.nat
    · simp [eq] at hj
      simpa [eq] using h.natBound j hj

structure Match (p : P) (g h : Data P) : Prop where
  table : ∀ d n x : O, d < ω₁ → n < ω → x < ω₁ → Stable p (g 5 [d,n,x]) (h 5 [d,n,x])
  word : ∀ n : O, n < ω → Stable p (g 6 [n]) (h 6 [n])
  other : ∀ i, i ≠ 5 → i ≠ 6 → g i = h i

variable {p : P} {g h : Data P} {v : Vals} {d : ℕ → ℕ}

theorem Match.point (m : Match p g h) (s : Sizes d v) (r i : ℕ) (js : List ℕ)
    (f : shape d r i js) :
    Stable p (g r (v i :: js.map v)) (h r (v i :: js.map v)) := by
  by_cases e : r = 5
  · subst r
    match js with
    | [j,k] =>
      simp only [shape,decide_eq_true_eq] at f
      exact m.table _ _ _ (s.muBound i f.1) (s.natBound j f.2.1) (s.muBound k f.2.2)
    | [] | [_] | _ :: _ :: _ :: _ => simp [shape] at f
  by_cases z : r = 6
  · subst r
    cases js with
    | nil =>
      simp only [shape,decide_eq_true_eq] at f
      exact m.word _ (s.natBound i f)
    | cons => simp [shape] at f
  rw [m.other r e z]
  exact Stable.refl p _

theorem Match.eval (m : Match p g h) {t : Bounded.Test} (scope : scopedInput d t)
    (s : Sizes d v) : Stable p (PsiBool.eval g v t) (PsiBool.eval h v t) := by
  induction t generalizing v d with
  | ordinal | lt | eq => exact Stable.refl p _
  | has r i js => exact m.point s r i js scope
  | neg t ih => exact (ih scope s).neg
  | and t u ih jh =>
    rw [scopedInput,Bool.and_eq_true] at scope
    exact (ih scope.1 s).and (jh scope.2 s)
  | or t u ih jh =>
    rw [scopedInput,Bool.and_eq_true] at scope
    exact (ih scope.1 s).or (jh scope.2 s)
  | imp t u ih jh =>
    rw [scopedInput,Bool.and_eq_true] at scope
    exact (ih scope.1 s).neg.or (jh scope.2 s)
  | iff t u ih jh =>
    rw [scopedInput,Bool.and_eq_true] at scope
    have a := ih scope.1 s
    have b := jh scope.2 s
    exact (a.neg.or b).and (b.neg.or a)
  | all a i t ih =>
    rw [scopedInput,Bool.and_eq_true,decide_eq_true_eq] at scope
    rw [PsiBool.eval,PsiBool.eval]
    exact Stable.all fun x => ih scope.2 (s.push scope.1 x)
  | ex a i t ih =>
    rw [scopedInput,Bool.and_eq_true,decide_eq_true_eq] at scope
    rw [PsiBool.eval,PsiBool.eval]
    exact Stable.ex fun x => ih scope.2 (s.push scope.1 x)

theorem Match.bounds (m : Match p g h) (a b c : O) :
    Stable p (limits g a b c) (limits h a b c) := by
  rw [← limits_eq,← limits_eq]
  exact m.eval (d := fun _ => 2) (by rfl) ⟨rfl,rfl,by simp,by simp⟩

theorem data_determination {t u : Table P} {r f : Word P}
    (a : ∀ d n x : O, d < ω₁ → n < ω → x < ω₁ → Stable p (t d n x) (u d n x))
    (b : ∀ n : O, n < ω → Stable p (r n) (f n))
    (K : Grid P) (w : Data P) :
    Match p (data (tab t) (unary r) K w) (data (tab u) (unary f) K w) := by
  refine ⟨a,b,?_⟩
  intro i l m
  unfold data
  split <;> first | rfl | contradiction

theorem sides_stable {t u : Table P} {r f : Word P}
    (b : ∀ n : O, n < ω → Stable p (r n) (f n)) (K : Grid P) (w : Data P) :
    Stable p (sides (data (tab t) (unary r) K w)) (sides (data (tab u) (unary f) K w)) := by
  unfold sides allO
  apply Stable.all
  intro i
  have h := b _ i.toOrd.property
  exact (h.neg.or (Stable.refl p _)).and (h.neg.neg.or (Stable.refl p _))


end
end Moore.PsiBool
