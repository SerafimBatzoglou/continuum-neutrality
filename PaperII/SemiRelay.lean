import PaperII.SemiBound

/-! # Relative continuation of a single generic filter

The output filter can be fixed in advance. Its lower bound is
chosen after fixing an outer model and an initial condition. -/
namespace PaperII.Towers.Outer
open Set Neutral.Long HighPath
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L} {m : Hull W}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {X : Type} [Preorder X] {G H : Set (Whole L)}
open Hull (Bounds)


structure Relay (m : Hull W) (B : Set (Stage θ)) (X : Type) [Preorder X] where
  knows : X → Set (Set (Whole L))
  add : ∀ x p, ∃ y, x ≤ y ∧ p ∈ knows y
  limit : ∀ f : ℕ → X, Monotone f → ∃ x, ∀ n, f n ≤ x
  support : X → Model L → Prop
  existsU : ∀ x, ∃ U, support x U
  prev : ∀ {x y U}, x ≤ y → support y U → support x U
  master : Model L → X → X → Set (Stage θ) → Whole L → Prop
  split : ∀ {U x y z}, x ≤ y → y ≤ z → ∀ A r, master U x z A r →
    master U x y A r ∧ master U y z A r
  start : ∀ {U x y}, support y U → x ≤ y → ∀ r, master U x y ∅ r
  lower : ∀ {U x y A p r}, master U x y A p → Le W A r p → master U x y A r
  upgrade : ∀ {U x y}, x ≤ y → support y U → ∀ A ∈ m.spans, ∀ C ∈ m.spans,
    Lower A → Lower C → A ⊆ C → C ⊆ B →
    ∀ H ∈ knows x, ∀ r, master U x y A r → Can W A C H r →
      ∃ q, Agree A r q ∧ Bounds W C H q ∧ master U x y C q
  step : ∀ i ∈ m.times, i ∈ B → ∀ G, m.Filter (Iio i) G →
    ∀ p ∈ G, ∀ x, ∃ y, x ≤ y ∧ ∃ J, m.Filter (Iic i) J ∧ p ∈ J ∧ ∃ q,
      ∀ U r, Bounds W (Iio i) G r → master U x y (Iio i) r →
        Bounds W (Iic i) J (paste (Iio i) r q)

namespace Relay
variable {s : Relay m D X}

def Reach (s : Relay m D X) (B : Set (Stage θ)) :=
  ∀ A ∈ m.spans, Lower A → A ⊆ B →
  ∀ G, m.Filter A G → ∀ p ∈ G, ∀ x : X,
    ∃ y, x ≤ y ∧ ∃ J, m.Filter B J ∧ p ∈ J ∧ J ∈ s.knows y ∧
      ∀ U, s.support y U → ∀ r, Bounds W A G r → s.master U x y A r →
        ∃ q, Agree A r q ∧ Bounds W B J q

theorem same (g : m.Filter A G) (k : p ∈ G) (x : X) :
    ∃ y, x ≤ y ∧ ∃ J, m.Filter A J ∧ p ∈ J ∧ J ∈ s.knows y ∧
      ∀ U, s.support y U → ∀ r, Bounds W A G r → s.master U x y A r →
        ∃ q, Agree A r q ∧ Bounds W A J q := by
  obtain ⟨y,l,w⟩ := s.add x G
  exact ⟨y,l,G,g,k,w,fun _ _ r e _ => ⟨r,fun _ _ => rfl,e⟩⟩

theorem improve {x y z : X} (h : y ≤ z) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) (bd : B ⊆ D) (u : A ∈ m.spans) (v : B ∈ m.spans)
    (l : x ≤ y) (k : H ∈ s.knows y)
    (t : ∀ U, s.support y U → ∀ r, Bounds W A G r → s.master U x y A r →
      ∃ q, Agree A r q ∧ Bounds W B H q) :
    ∀ U, s.support z U → ∀ r, Bounds W A G r → s.master U x z A r →
      ∃ q, Agree A r q ∧ Bounds W B H q ∧ s.master U y z B q := by
  intro U o r g p
  obtain ⟨a₁,a₂⟩ := s.split l h _ _ p
  apply s.upgrade h o _ u _ v a b ab bd H k r a₂
  exact fun _ e => t _ (s.prev h o) _ (fun _ j => e.trans (g _ j)) (s.lower a₁ e)

theorem successor (ii : i ∈ m.times) (d : Iic i ⊆ D)
    (ih : Reach s (Iio i)) : Reach s (Iic i) := by
  intro A a f l G g p k x
  by_cases h : i ∈ A
  · have w : Iic i ⊆ A := by
      intro j m
      rcases lt_or_eq_of_le (show j ≤ i from m) with z|rfl
      · exact f _ h z
      exact h
    obtain rfl := Subset.antisymm l w
    exact same g k x
  have u := before_missing f h
  obtain ⟨y,b,J,e,t,c,j⟩ := ih A a f u G g p k x
  obtain ⟨z,r,H,n,m',w,k'⟩ := s.step _ ii (d (mem_Iic.mpr le_rfl)) J e _ t y
  obtain ⟨z',zz,keep⟩ := s.add z H
  refine ⟨z',b.trans (r.trans zz),H,n,m',keep,?_⟩
  intro U sup t' h' e'
  obtain ⟨v,o,lb,ma⟩ := improve r f (lower_io _) u (Iio_subset_Iic_self.trans d)
    a (m.closed.known i ii) b c j U (s.prev zz sup) t' h' (s.split (b.trans r) zz _ _ e').1
  exact ⟨_,fun j g => (o j g).trans ((paste_agree _ _ w) j (u g)).symm,k' U _ lb ma⟩

structure State (s : Relay m D X) (A : Set (Stage θ)) where
  G : Set (Whole L)
  ok : m.Filter A G
  p : Whole L
  member : p ∈ G
  stage : X

structure AdvancesTo (B : Set (Stage θ)) (E : Set (Whole L))
    (u : State s A) (v : State s C) : Prop where
  dense : v.p ∈ E
  step : Le W B v.p u.p
  earlier : v.p ∈ u.G
  grows : u.stage ≤ v.stage
  respond : ∀ z, v.stage ≤ z → ∀ U, s.support z U → ∀ r, Bounds W A u.G r →
    s.master U u.stage z A r →
    ∃ q, Agree A r q ∧ Bounds W C v.G q ∧ s.master U v.stage z C q

theorem advance (ab : A ⊆ C) (cb : C ⊆ B) (bd : B ⊆ D) (u : A ∈ m.spans)
    (w : B ∈ m.spans) (t : C ∈ m.spans) (a : Lower A) (b : Lower B) (c : Lower C)
    (v : Valid W B) {E : Set (Whole L)} (e : E ∈ m.dense) (d : Dense W B E)
    (ih : Reach s C) (x : State s A) :
    ∃ y : State s C, AdvancesTo B E x y := by
  obtain ⟨p,h,k,l⟩ := x.ok.next x.member v a b (ab.trans cb) u w e d
  obtain ⟨y,f,G,o,j,m,g⟩ := ih A u a ab x.G x.ok p h x.stage
  exact ⟨⟨G,o,p,j,y⟩,k,l,h,f,fun _ z =>
    improve z a c ab (cb.trans bd) u t f m g⟩

variable {J : ℕ → Set (Stage θ)} {Z : ℕ → Set (Whole L)}
  {x : ∀ n, State s (J n)}

def generated (B : Set (Stage θ)) (x : ∀ n, State s (J n)) : Set (Whole L) :=
  {y ∈ m.plans | ∃ n, Le W B (x n).p y}

theorem generated_ok (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (all : ∀ E ∈ m.dense, Dense W B E → ∃ n, Z n = E) :
    m.Filter B (generated B x) ∧ (x 0).p ∈ generated B x := by
  have later {j k : ℕ} (h : j ≤ k) : Le W B (x k).p (x j).p := by
    induction k,h using Nat.le_induction with
    | base => exact Le.self _ _ _
    | succ k _ ih => exact (path k).step.trans ih
  have kept (n : ℕ) : (x n).p ∈ generated B x :=
    ⟨(x n).ok.sub (x n).member,n,Le.self _ _ _⟩
  refine ⟨⟨fun _ h => h.1,?_,?_,?_⟩,kept 0⟩
  · rintro _ ⟨_,j,h⟩ _ ⟨_,k,g⟩
    exact ⟨_,kept (max j k),(later (le_max_left ..)).trans h,(later (le_max_right ..)).trans g⟩
  · rintro _ ⟨_,j,h⟩ y m l
    exact ⟨m,j,h.trans l⟩
  intro E a d
  obtain ⟨i,rfl⟩ := all E a (fun p => by
    obtain ⟨y,l,h⟩ := d p
    exact ⟨y,h,l⟩)
  exact ⟨_,kept (i+1),(path i).dense⟩

theorem generated_bound (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (v : Valid W B) (b : Lower B) (mon : Monotone J)
    (cover : ∀ i ∈ m.times, i ∈ B → ∃ n, i ∈ J n)
    (hit : ∀ n, Le W (J n) q (x n).p) : Bounds W B (generated B x) q := by
  have later {j k : ℕ} (h : j ≤ k) : Le W B (x k).p (x j).p := by
    induction k,h using Nat.le_induction with
    | base => exact Le.self _ _ _
    | succ k _ ih => exact (path k).step.trans ih
  rintro y ⟨_,n,l⟩
  refine Le.trans ?_ l
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro k
    by_cases u : i ∈ used (x n).p.val
    · obtain ⟨j,h⟩ := cover _ (m.closed.support _ ((x n).ok.sub (x n).member) u) k
      exact (W i).le_trans _ _ _ (hit (max n j) i (mon (le_max_right n j) h))
        (later (le_max_left n j) _ k)
    have a : (x n).p.val i = none := not_not.mp u
    change (W i).le (q.view i) ((x n).p.cut i,(x n).p.val i)
    rw [a]
    exact (v i k).empty (Le.cut (W := W) fun j h => ih j h (b i k h))

theorem uniform (path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)))
    (v : Valid W B) (b : Lower B) (mon : Monotone J)
    (low : ∀ n, Lower (J n)) (cover : ∀ i ∈ m.times, i ∈ B → ∃ n, i ∈ J n) :
    ∃ y, (x 0).stage ≤ y ∧ generated B x ∈ s.knows y ∧
      ∀ U, s.support y U → ∀ r, Bounds W (J 0) (x 0).G r → s.master U (x 0).stage y (J 0) r →
        ∃ q, Agree (J 0) r q ∧ Bounds W B (generated B x) q := by
  obtain ⟨z,g⟩ := s.limit (fun n => (x n).stage)
    (monotone_nat_of_le_succ (fun n => (path n).grows))
  obtain ⟨y,l,u⟩ := s.add z (generated B x)
  refine ⟨y,(g 0).trans l,u,?_⟩
  intro U o r a d
  let Y (n : ℕ) := {t : Whole L // Bounds W (J n) (x n).G t ∧
    s.master U (x n).stage z (J n) t}
  have each (n) (t : Y n) : ∃ w : Y (n+1), Agree (J n) t.val w.val := by
    obtain ⟨q,e,k⟩ := (path n).respond z (g (n+1)) U (s.prev l o) _ t.property.1 t.property.2
    exact ⟨⟨q,k⟩,e⟩
  choose f hf using each
  let t : ∀ n, Y n := Nat.rec (motive := fun n => Y n)
    ⟨r,a,(s.split (g 0) l _ _ d).1⟩ f
  let w := fun n => (t (n+1)).val
  have eq (n) : Hull.Context.build J w r n = (t n).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Hull.Context.build,ih]
      apply Plan.ext
      funext i
      by_cases h : i ∈ J n
      · exact (ite_eq_left h).trans (hf n (t n) i h)
      exact ite_eq_right h
  obtain ⟨q,_,e⟩ := Hull.Context.fused mon w r
  refine ⟨paste (J 0) r q,(paste_agree _ _ _).symm,generated_bound path v b mon cover ?_⟩
  intro n
  have k := e r n
  rw [eq] at k
  exact (k.le W (low n)).trans ((t n).property.1 _ (x n).member)

theorem limits (v : Valid W B) (b : Lower B) (bd : B ⊆ D) (hb : B ∈ m.spans)
    (lim : ∀ i ∈ B, ∃ j ∈ B, i < j)
    (ih : ∀ i ∈ B, i ∈ m.times → Reach s (Iio i)) : Reach s B := by
  intro A ha a ab G g p kp y
  by_cases h : B ⊆ A
  · obtain rfl := Subset.antisymm ab h
    exact same g kp y
  obtain ⟨J,rfl,mon,info,cover⟩ := HighPath.stages m.closed a ha hb h lim
  have top : Dense W B univ := fun p => ⟨p,trivial,Le.self _ _ _⟩
  obtain ⟨Z,e⟩ := (m.closed.families.mono
    (show {E ∈ m.dense | Dense W B E} ⊆ m.dense from fun _ e => e.1)).exists_eq_range
      ⟨univ,m.closed.top,top⟩
  have prop (n) : Lower (J n) ∧ J n ⊆ B ∧ J n ∈ m.spans := by
    cases n with
    | zero => exact ⟨a,ab,ha⟩
    | succ n =>
      obtain ⟨i,t,k,r⟩ := info n
      rw [r]
      exact ⟨lower_io _,b i k,m.closed.known _ t⟩
  have move (n) (x : State s (J n)) : ∃ z : State s (J (n+1)), AdvancesTo B (Z n) x z := by
    have t : Z n ∈ {F ∈ m.dense | Dense W B F} := by rw [e]; exact mem_range_self _
    obtain ⟨i,r,o,l⟩ := info n
    have u : Reach s (J (n+1)) := by rw [l]; exact ih i o r
    exact advance (mon (Nat.le_succ n)) (prop _).2.1 bd (prop n).2.2 hb (prop _).2.2
      (prop n).1 b (prop _).1 v t.1 t.2 u x
  choose f hf using move
  let x : ∀ n, State s (J n) := Nat.rec ⟨G,g,p,kp,y⟩ f
  have path : ∀ n, AdvancesTo B (Z n) (x n) (x (n+1)) := fun n => hf n (x n)
  obtain ⟨k,l⟩ := generated_ok path (fun F m d => mem_range.mp
    (e ▸ (show F ∈ {U ∈ _ | Dense W B U} from ⟨m,d⟩)))
  obtain ⟨z,h,t⟩ := uniform path v b mon (fun n => (prop n).1) cover
  exact ⟨z,h,generated B x,k,l,t⟩

theorem reach (s : Relay m D X) (v : Valid W D) (b : Lower D) (hb : D ∈ m.spans) :
    Reach s D := by
  have prove (A) (u : A ⊆ D) (a : Lower A) (ha : A ∈ m.spans)
      (ih : ∀ i ∈ A, i ∈ m.times → Reach s (Iio i)) : Reach s A := by
    by_cases h : ∀ i ∈ A, ∃ j ∈ A, i < j
    · exact limits (fun i m => v i (u m)) a u ha h ih
    push Not at h
    obtain ⟨i,f,g⟩ := h
    have e : A = Iic i := by
      apply Subset.antisymm (fun j l => g j l)
      intro j l
      rcases lt_or_eq_of_le (show j ≤ i from l) with k|rfl
      · exact a i f k
      exact f
    subst A
    exact successor (m.closed.greatest _ ha) u (ih i f (m.closed.greatest _ ha))
  apply prove D Subset.rfl b hb
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro t k
    exact prove _ (b i t) (lower_io _) (m.closed.known i k) (fun j l => ih j l (b i t l))

theorem total [Nonempty X] (s : Relay m D X) (v : Valid W D) (b : Lower D)
    (hb : D ∈ m.spans) (k : p ∈ m.plans) :
    ∃ q, Le W D q p ∧ ∀ E ∈ m.dense, Dense W D E → ∃ y ∈ E, y ∈ m.plans ∧ Le W D q y := by
  have l (r t : Whole L) : Le W ∅ r t := fun _ h => (notMem_empty _ h).elim
  have f : m.Filter ∅ m.plans := by
    refine ⟨Subset.rfl,fun _ _ _ _ => ⟨p,k,l _ _,l _ _⟩,fun _ _ _ h _ => h,?_⟩
    intro E e d
    obtain ⟨y,_,h⟩ := d p
    exact m.closed.reflect _ e ⟨y,h⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y,h,J,t,d,_,g⟩ := s.reach v b hb _ m.empty
    (fun _ a => (notMem_empty _ a).elim) (empty_subset _) _ f _ k x
  obtain ⟨U,c⟩ := s.existsU y
  obtain ⟨q,_,u⟩ := g U c p (fun _ _ => l _ _) (s.start c h p)
  refine ⟨_,u _ d,?_⟩
  intro E e a
  obtain ⟨w,j,z⟩ := t.hits _ e fun r => by
    obtain ⟨w,g,c⟩ := a r
    exact ⟨w,c,g⟩
  exact ⟨w,z,t.sub j,u _ j⟩


end Relay
end
end PaperII.Towers.Outer
