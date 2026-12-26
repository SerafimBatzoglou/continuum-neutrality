import Neutral.WFinish

/-!
# Prefix calculus for the weak preparation

All comparison relations act on the *same* ambient type of countably
supported plans. A coordinate off the prefix is discarded only in the
comparison. This lets a dense set on a long order be turned into a
predicate on short orders without changing its type.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

def Lower (A : Set (Stage θ)) := ∀ i ∈ A, Iio i ⊆ A

theorem lower_io (i : Stage θ) : Lower (Iio i) :=
  fun j l k h => show k < i from lt_trans (show k < j from h) l

theorem lower_ic (i : Stage θ) : Lower (Iic i) :=
  fun _ l _ h => h.le.trans (show _ ≤ i from l)

def Le (W : Run L) (A : Set (Stage θ)) (p q : Whole L) :=
  ∀ i ∈ A, (W i).le (p.view i) (q.view i)

theorem Le.self (W : Run L) (A) (p) : Le W A p p := fun i _ => (W i).le_refl _

theorem Le.trans (u : Le W A p q) (v : Le W A q r) : Le W A p r :=
  fun i e => (W i).le_trans _ _ _ (u i e) (v i e)

theorem Le.sub (u : Le W A p q) (a : B ⊆ A) : Le W B p q :=
  fun i e => u i (a e)

theorem Le.cut (l : Le W (Iio i) p q) : (W.before i).le (p.cut i) (q.cut i) := by
  intro j m
  rw [Plan.earlier _ m,Plan.earlier _ m]
  exact l _ m

theorem of_cut (l : (W.before i).le (p.cut i) (q.cut i)) : Le W (Iio i) p q := by
  intro j m
  have h := l j m
  rwa [Plan.earlier _ m,Plan.earlier _ m] at h

theorem at_step (l : Law (W.before i) (W i)) :
    Le W (Iic i) p q ↔ (W i).le (p.view i) (q.view i) := by
  refine ⟨fun h => h i (le_refl i), fun h j u => ?_⟩
  rcases lt_or_eq_of_le (show j ≤ i from u) with g|rfl
  · exact (of_cut (p := p) (q := q) (l.base h)) j g
  exact h

def Agree (A : Set (Stage θ)) (p q : Whole L) :=
  ∀ i ∈ A, p.val i = q.val i

theorem Agree.symm (e : Agree A p q) : Agree A q p := fun i m => (e i m).symm

theorem Agree.sub (e : Agree A p q) (l : B ⊆ A) : Agree B p q :=
  fun i m => e i (l m)

theorem Agree.view (e : Agree A p q) (a : Lower A) (m : i ∈ A) :
    p.view i = q.view i := by
  refine Prod.ext ?_ (e i m)
  change p.cut i = q.cut i
  apply Plan.ext
  funext j
  by_cases h : j < i
  · simp [Plan.cut,h,e j (a _ m h)]
  simp [Plan.cut,h]

theorem Agree.le (W : Run L) (a : Lower A) (e : Agree A p q) : Le W A p q :=
  fun i m => (e.view a m) ▸ (W i).le_refl _

def Valid (W : Run L) (A : Set (Stage θ)) :=
  ∀ i ∈ A, Law (W.before i) (W i)

def paste (A : Set (Stage θ)) (p q : Whole L) : Whole L where
  val i := if i ∈ A then p.val i else q.val i
  small := by
    refine (p.small.union q.small).mono ?_
    intro i h
    by_cases m : i ∈ A
    · exact Or.inl (fun z => h ((ite_eq_left m).trans z))
    exact Or.inr (fun z => h ((ite_eq_right m).trans z))
  within := subset_univ _

theorem paste_agree (A : Set (Stage θ)) (p q : Whole L) : Agree A (paste A p q) p :=
  fun _ h => ite_eq_left h

theorem paste_le (v : Valid W B) (a : Lower A) (b : Lower B) (l : Le W A p q) :
    Le W B (paste A p q) q := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    by_cases k : i ∈ A
    · rw [(paste_agree _ _ _).view a k]
      exact l _ k
    change (W i).le ((paste A p q).cut i,(paste A p q).val i) (q.cut i,q.val i)
    have e : (paste A p q).val i = q.val i := ite_eq_right k
    rw [e]
    exact (v _ m).same (Le.cut (W := W) fun j u => ih j u (b _ m u)) _

def Dense (W : Run L) (A : Set (Stage θ)) (D : Set (Whole L)) :=
  ∀ p, ∃ d ∈ D, Le W A d p

def Master (W : Run L) (A : Set (Stage θ)) (M : Set (Whole L))
    (N : Set (Set (Whole L))) (p : Whole L) :=
  ∀ D ∈ N, Dense W A D → ∀ r, Le W A r p →
    ∃ d ∈ M, d ∈ D ∧ ∃ t, Le W A t r ∧ Le W A t d

variable {M : Set (Whole L)} {N : Set (Set (Whole L))}

theorem Master.below (h : Master W A M N p) (l : Le W A q p) : Master W A M N q :=
  fun _ m d _ b => h _ m d _ (b.trans l)

/-- An earlier name for a later condition from a countable hull.
The name need only be total below the specified master condition. -/
structure Tail (W : Run L) (A : Set (Stage θ)) (M : Set (Whole L)) (p : Whole L) where
  picks : Whole L → Whole L → Prop
  down : ∀ {t u y}, Le W A t u → picks u y → picks t y
  single : ∀ {t y z}, picks t y → picks t z → y = z
  known : ∀ {t y}, picks t y → y ∈ M
  below : ∀ {t y}, picks t y → Le W A t y
  total : ∀ t, Le W A t p → ∃ u, Le W A u t ∧ ∃ y, picks u y

def Covers (s : Tail W A M p) (B : Set (Stage θ)) (q : Whole L) :=
  ∀ t y, Le W B t q → s.picks t y → Le W B t y

theorem thin {R : Whole L → Whole L → Prop}
    (down : ∀ {t u y}, Le W A t u → R u y → R t y)
    (known : ∀ {t y}, R t y → y ∈ M)
    (below : ∀ {t y}, R t y → Le W A t y)
    (total : ∀ t, Le W A t p → ∃ u, Le W A u t ∧ ∃ y, R u y) :
    ∃ s : Tail W A M p, ∀ t y, s.picks t y → R t y := by
  let _ : Preorder (Whole L) := {
    le := Le W A
    le_refl := Le.self W A
    le_trans := fun _ _ _ => Le.trans }
  obtain ⟨T,sub,anti,maxi⟩ := antichain {x | ∃ y, R x y}
  choose f hf using (show ∀ t : T, ∃ y, R t.val y from fun t => sub t.property)
  let S (t y : Whole L) := ∃ u : T, t ≤ u.val ∧ f u = y
  have step (t y) (h : S t y) : R t y := by
    obtain ⟨u,l,rfl⟩ := h
    exact down l (hf u)
  refine ⟨⟨S,?_,?_,fun h => known (step _ _ h),fun h => below (step _ _ h),?_⟩,step⟩
  · rintro t u y l ⟨v,g,rfl⟩
    exact ⟨v,l.trans g,rfl⟩
  · rintro t y z ⟨u,l,rfl⟩ ⟨v,g,rfl⟩
    exact congrArg f (Subtype.ext (Classical.byContradiction fun ne => anti u.property v.property ne ⟨t,l,g⟩))
  intro t l
  obtain ⟨u,g,y,h⟩ := total t l
  obtain ⟨v,b,w,j,k⟩ := maxi u ⟨y,h⟩
  exact ⟨w,Le.trans j g,_,⟨v,b⟩,k,rfl⟩

/-- Order comparison at a letter can be verified on a dense set
of stronger prefixes, provided the prefix comparison already holds. -/
def Regular (W : Run L) (B : Set (Stage θ)) :=
  ∀ i ∈ B, ∀ p q : Whole L, Le W (Iio i) p q →
    (∀ t, Le W (Iio i) t p →
      ∃ v, Le W (Iio i) v t ∧ (W i).le (v.cut i,p.val i) (q.view i)) →
    (W i).le (p.view i) (q.view i)

theorem regular {t : Weak.Tests θ} {U : Run (Weak.labels θ)} (h : Safe (Weak.Allowed t) U B) :
    Regular U B := by
  intro i m p q l d
  obtain ⟨A,_,c,e⟩ := h i m
  let _ := U.before i
  rw [e]
  refine ⟨l.cut,?_⟩
  intro u g x y b f
  apply Value.regular
  intro r k
  obtain ⟨v,j,w⟩ := d r.send (of_cut (by rw [Plan.restore]; exact k.trans g))
  rw [e] at w
  have s := j.cut
  rw [Plan.restore] at s
  exact ⟨_,s,w.2 _ le_rfl _ _ (Value.down _ (s.trans k) b) (Value.down _ (s.trans k) f)⟩

end
end PaperII.HighPath
