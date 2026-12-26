import PaperII.CHSecondDiagram
import Neutral.Widths

/-! # The diagram step for a guarded address -/
namespace PaperII.CHSecond
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {p q : P} {δ : I} {s t : Part}

variable {T : Task P}

namespace Filter
open Moore.PsiBool Ordinal
open Continuum.Value (some_at all_at imp_at)
variable {X : Data P} {a b c : O} {i j : I}

theorem edit {L : Ladder δ} {w v : Writer} {z : Word} (h : Writes (w ∘ L.seq) z)
    {F : Set I} (fin : F.Finite) (e : ∀ i < δ, i ∉ F → v i = w i) :
    Writes (v ∘ L.seq) z := by
  obtain ⟨m,a⟩ := finite_tail L fin
  have k (n) (b : m ≤ n) : (v ∘ L.seq) n = (w ∘ L.seq) n := e _ (L.low n) (a _ b)
  obtain ⟨⟨i,b⟩,d⟩ := h
  refine ⟨⟨max m i,fun n l => ?_⟩,?_⟩
  · rw [k n (max_le_iff.mp l).1]
    exact b _ (max_le_iff.mp l).2
  intro j
  obtain ⟨t,c⟩ := d j
  refine ⟨max m t,fun n l => ?_⟩
  rw [k n (max_le_iff.mp l).1]
  exact c _ (max_le_iff.mp l).2

/-- An arbitrary guarded request, before taking a single step.
The predicate 'on' records that the whole input guard has passed
and its three ordinal parameters have been decided. -/
structure Request (P : Type) [Preorder P] where
  data : Data P
  N : Prefix.Input P
  on : P → Address → Prop
  down : ∀ {p q A}, q ≤ p → on p A → on q A
  unique : ∀ {p A B}, on p A → on p B → A = B
  rows : ∀ {p A}, on p A → (filtration data A.a A.b A.c).atCond p

namespace Request
variable (R : Request P) {A : Address}

def Off (p : P) := ∀ q ≤ p, ∀ A, ¬R.on q A

def Good (δ : I) (w : Writer) (p : P) :=
  R.Off p ∨ ∃ A, R.on p A ∧ ∃ y : Row δ, R.N.fixes p y ∧
    ∃ D : Diagram A δ, D.Realizes R.data p ∧ Writes (w ∘ y.1.seq) D.real

theorem good_down {w : Writer} (h : R.Good δ w p) (l : q ≤ p) : R.Good δ w q := by
  rcases h with h|⟨A,u,y,a,D,b,m⟩
  · exact Or.inl fun r k => h r (k.trans l)
  exact Or.inr ⟨A,R.down l u,y,R.N.down l a,D,b.down l,m⟩

def task (tot : Total P) : Task P where
  test δ w := Value.close (R.Good δ w)
  stable _ _ _ _ _ fin e _ h := by
    intro q l
    obtain ⟨r,d,v|⟨A,u,y,a,D,b,m⟩⟩ := h q l
    · exact ⟨r,d,Or.inl v⟩
    exact ⟨r,d,Or.inr ⟨A,u,y,a,D,b,edit m fin e⟩⟩
  solve δ m p := by
    by_cases b : R.Off p
    · obtain ⟨C,v⟩ := ladder_exists
      exact ⟨p,le_rfl,points C v m,fun _ => false,fun f _ q l =>
        ⟨q,le_rfl,R.good_down (Or.inl b) l⟩⟩
    unfold Off at b
    push Not at b
    obtain ⟨q,l,A,v⟩ := b
    obtain ⟨r,d,D,u⟩ := draw tot (R.rows v) δ
    obtain ⟨s,t,y,k⟩ := R.N.decide tot m r
    exact ⟨s,t.trans (d.trans l),y.1,D.real,fun w h z g =>
      ⟨z,le_rfl,R.good_down (Or.inr ⟨A,R.down (t.trans d) v,y,k,D,u.down t,h⟩) g⟩⟩

variable {R} {Q : Type} [Preorder Q] {π : Projection Q P}
  {f : UBool.WriterName Q} {r u : Q}

def Result (R : Request P) (π : Projection Q P) (f : UBool.WriterName Q)
    (r : Q) {A : Address} {δ : I} (D : Diagram A δ) :=
  D.Realizes R.data (π.proj r) ∧ ∃ y : Row δ, ∃ w : Writer,
    R.N.fixes (π.proj r) y ∧ (∀ n, (f (y.1.seq n)).pick r (w (y.1.seq n))) ∧
    Writes (w ∘ y.1.seq) D.real

theorem Result.down {D : Diagram A δ} (h : R.Result π f r D) (l : u ≤ r) :
    R.Result π f u D := by
  obtain ⟨d,y,w,b,k,z⟩ := h
  exact ⟨d.down (π.mono l),y,w,R.N.down (π.mono l) b,fun n => (f _).down l (k n),z⟩

theorem read {tot : Total P} (served : (R.task tot).Served π) :
    ∃ f : UBool.WriterName Q, ∀ r A, R.on (π.proj r) A → ∀ δ, AtLimit δ →
      ∃ u ≤ r, ∃ D : Diagram A δ, R.Result π f u D := by
  obtain ⟨f,g⟩ := served
  refine ⟨f,?_⟩
  intro r A a δ h
  obtain ⟨u,l,w,v,k⟩ := g δ h r
  obtain ⟨p,d,m|⟨B,t,y,b,D,x,z⟩⟩ := v (π.proj u) le_rfl
  · exact (m p le_rfl _ (R.down (d.trans (π.mono l)) a)).elim
  obtain rfl := R.unique (R.down (d.trans (π.mono l)) a) t
  obtain ⟨s,i,j⟩ := π.lift u p d
  exact ⟨s,i.trans l,D,x.down j,y,w,R.N.down j b,fun n =>
    (f _).down i (k _ (y.1.low n)),z⟩

theorem choices {tot : Total P} (served : (R.task tot).Served π) (a : R.on (π.proj r) A) :
    ∃ (f : UBool.WriterName Q) (Z : ∀ δ, Choice Q (Diagram A δ)),
      ∀ δ, AtLimit δ → ∀ q ≤ r, ∀ D, (Z δ).pick q D → R.Result π f q D := by
  obtain ⟨f,g⟩ := read served
  have build (δ) : ∃ Z : Choice Q (Diagram A δ),
      ∀ q D, Z.pick q D → ∀ v ≤ q, v ≤ r → AtLimit δ → R.Result π f v D := by
    apply Choice.choose
    · intro q
      by_cases m : Compatible q r ∧ AtLimit δ
      · obtain ⟨⟨u,d,k⟩,l⟩ := m
        obtain ⟨v,e,D,b⟩ := g u _ (R.down (π.mono k) a) δ l
        exact ⟨v,e.trans d,D,fun _ t _ _ => b.down t⟩
      obtain ⟨_,_,D,_⟩ := draw tot (R.rows a) δ
      exact ⟨q,le_rfl,D,fun v d k l => (m ⟨⟨v,d,k⟩,l⟩).elim⟩
    exact fun _ _ _ l h v d => h v (d.trans l)
  choose Z e using build
  exact ⟨f,Z,fun δ h q k D x => e δ q D x q le_rfl k h⟩
end Request

end Filter

end
end PaperII.CHSecond
