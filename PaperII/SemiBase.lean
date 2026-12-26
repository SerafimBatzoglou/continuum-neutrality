import PaperII.SemiFusion
import PaperII.TowerUpgrade

/-! # Relative extension with one outer support model

The outer model is fixed. Only the smaller models must pass the
labelled tests. A family can be expanded after strengthening the
starting condition, with all its dense requests on the starting cut
then resolved by actual ground witnesses. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

def KnowsAll {J : Type} (K : Knows (Cell L)) (U : Model L) (M : J → Model L)
    [LinearOrder J] (j : J) :=
  ∀ i ≥ j, K (M '' Ici i) U ∧ ∀ k ≥ i, K (M '' Ico i k) U

variable {J : Type} [LinearOrder J] {M N : J → Model L} {j : J}

structure Active (ok : Model L → Prop) (K : Knows (Cell L)) (U : Model L)
    (M : J → Model L) (j : J) : Prop where
  good : ∀ i ≥ j, ok (M i)
  count : ∀ i ≥ j, (M i).Countable
  sub : ∀ i ≥ j, M i ⊆ U
  mono : ∀ i k, j ≤ i → i ≤ k → M i ⊆ M k
  before : ∀ i k u, j ≤ i → i ≤ k → k ≤ u → K (M '' Ico i k) (M u)
  known : KnowsAll K U M j

theorem Active.tail (c : Active ok K U M j) {k : J} (h : j ≤ k) : Active ok K U M k :=
  ⟨fun _ e => c.good _ (h.trans e), fun _ e => c.count _ (h.trans e),
    fun _ e => c.sub _ (h.trans e),fun _ _ e => c.mono _ _ (h.trans e),
    fun _ _ _ e => c.before _ _ _ (h.trans e),fun _ e => c.known _ (h.trans e)⟩

theorem Active.chain [OrderBot J] (c : Active ok K U M ⊥) : Chain ok K M :=
  ⟨fun _ => c.good _ bot_le,fun _ => c.count _ bot_le,
    fun _ _ h => c.mono _ _ bot_le h,fun _ _ _ => c.before _ _ _ bot_le⟩

def Fixed (W : Run L) (m : Model L) (A : Set (Stage θ)) (r : Whole L) :=
  ∀ E ∈ groups m, Dense W A E → ∃ y ∈ plans m, y ∈ E ∧ Le W A r y

def Over (W : Run L) (T : MasterTest L) (s : Family (Cell L))
    (B : Set (Stage θ)) (p q : Whole L) :=
  Le W B q p ∧ ∀ m ∈ s, T m B q

def Full (W : Run L) (T : MasterTest L) (U : Model L) (s : Family (Cell L))
    (A B : Set (Stage θ)) (p r : Whole L) :=
  ∃ q, Agree A r q ∧ Over W T s B p q ∧ ordinary W U B q ∧
    Solo.Restricted A B (times U) q

def Loose (W : Run L) (T : MasterTest L) (s : Family (Cell L))
    (A B : Set (Stage θ)) (p r : Whole L) :=
  ∃ q, Agree A r q ∧ Over W T s B p q

theorem Full.loose (h : Full W T U s A B p r) : Loose W T s A B p r :=
  h.imp fun _ t => ⟨t.1,t.2.1⟩

def GoodBase (W : Run L) (T : MasterTest L) (U : Model L)
    (M : J → Model L) (j : J) (A : Set (Stage θ)) (p r : Whole L) :=
  ordinary W U A r ∧ Le W A r p ∧ ∀ i ≥ j, T (M i) A r

theorem GoodBase.below (h : GoodBase W T U M j A p r) (d : Down W T) (l : Le W A q r) :
    GoodBase W T U M j A p q :=
  ⟨ordinary_down h.1 l,l.trans h.2.1,fun _ k => d (h.2.2 _ k) l⟩

def Extends (T : MasterTest L) (m n : Model L) :=
  m ⊆ n ∧ ∀ A r, T n A r → T m A r

structure Expanded (W : Run L) (T : MasterTest L) (ok : Model L → Prop)
    (K : Knows (Cell L)) (U : Model L) (M : J → Model L) (j : J)
    (A : Set (Stage θ)) (r : Whole L) (N : J → Model L) : Prop where
  active : Active ok K U N j
  fixed : ∀ i ≥ j, Fixed W (N i) A r
  grows : ∀ i ≥ j, Extends T (M i) (N i)

def Result (W : Run L) (T : MasterTest L) (B : Set (Stage θ))
    (ok : Model L → Prop) (K : Knows (Cell L)) (U : Model L)
    (M : J → Model L) (j : J) :=
  Active ok K U M j → B ∈ spans (M j) →
    ∀ A ∈ spans (M j), Lower A → A ⊆ B → ∀ p ∈ plans (M j), ∀ r,
      GoodBase W T U M j A p r → Full W T U (M '' Ici j) A B p r

def All (W : Run L) (T : MasterTest L) (B : Set (Stage θ))
    (ok : Model L → Prop) (K : Knows (Cell L)) (U : Model L) :=
  ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J]
    (M : J → Model L) (j : J), Result W T B ok K U M j

def Earlier (W : Run L) (T : MasterTest L) (B : Set (Stage θ))
    (ok : Model L → Prop) (K : Knows (Cell L)) (U : Model L) (J : Type)
    [LinearOrder J] :=
  ∀ M : J → Model L, ∀ i j, i < j → Active ok K U M i → B ∈ spans (M i) →
    ∀ A ∈ spans (M i), Lower A → A ⊆ B → ∀ p ∈ plans (M i), ∀ r,
      GoodBase W T U M i A p r → Loose W T (M '' Ico i j) A B p r

theorem Fixed.master (h : Fixed W m A r) : ordinary W m A r := by
  intro E e d q l
  obtain ⟨y,k,o,g⟩ := h E e d
  exact ⟨y,k,o,q,Le.self _ _ _,l.trans g⟩

structure Base (W : Run L) (T : MasterTest L) (D : Set (Stage θ)) (ok : Model L → Prop)
    (K : Knows (Cell L)) (U : Model L) : Prop where
  cd : Coded W D
  outer : ok U
  cl : ∀ m, ok m → Closed W (plans m) (groups m) (times m) (spans m)
  down : Down W T
  via : ∀ m, ok m → ∀ A p, ordinary W m A p → T m A p
  dense : ∀ m B p, (∀ v, Le W B v p → ∃ t, Le W B t v ∧ T m B t) → T m B p
  expand : ∀ {J : Type} [LinearOrder J] [Countable J] {M : J → Model L} {j : J},
    Active ok K U M j → ∀ A ∈ spans (M j), Lower A → A ⊂ D →
    ∀ p r, GoodBase W T U M j A p r → ∃ t, Le W A t r ∧
      ∃ N, Expanded W T ok K U M j A t N
  reflect : ∀ m, ok m → ∀ s, K s m → ∀ A ∈ spans m, ∀ B ∈ spans m, Lower A → Lower B →
    A ⊆ B → B ⊆ D → ∀ p ∈ plans m, ∀ r, Fixed W m A r → Loose W T s A B p r →
      ∃ q ∈ plans m, Agree A p q ∧ Over W T s B p (paste A r q)
  finish : ∀ s, K s U → ∀ A ∈ spans U, ∀ B ∈ spans U, Lower A → Lower B →
    A ⊆ B → B ⊆ D → ∀ p ∈ plans U, ∀ r, ordinary W U A r → Le W A r p →
      (∀ t, Le W A t r → ∃ u, Le W A u t ∧ Loose W T s A B p u) → Full W T U s A B p r
  alone : ∀ m, ok m → ∀ A ∈ spans m, ∀ B ∈ spans m, Lower A → Lower B →
    A ⊆ B → B ⊆ D → ∀ p ∈ plans m, ∀ r, Fixed W m A r → Le W A r p →
      ∃ q, Agree A r q ∧ ordinary W m B q ∧ Le W B q p
  one : ∀ i ∈ D, ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J]
    (M : J → Model L) (j : J), Active ok K U M j → i ∈ times (M j) →
    ∀ p ∈ plans (M j), ∀ r, Le W (Iio i) r p → (∀ k ≥ j, Fixed W (M k) (Iio i) r) →
      ∃ t, Le W (Iio i) t r ∧ Loose W T (M '' Ici j) (Iio i) (Iic i) p t

theorem Base.advance (f : Base W T D ok K U) [Countable J] (c : Active ok K U M j)
    (b : Lower B) (d : B ⊆ D) (hb : B ∈ spans (M j))
    (ha : A ∈ spans (M j)) (a : Lower A) (ab : A ⊆ B)
    (hp : p ∈ plans (M j)) (h : GoodBase W T U M j A p r)
    (solve : ∀ t N, Expanded W T ok K U M j A t N →
      GoodBase W T U M j A p t → ∃ u, Le W A u t ∧ Loose W T (N '' Ici j) A B p u) :
    Full W T U (M '' Ici j) A B p r := by
  by_cases l : D ⊆ A
  · obtain rfl := Subset.antisymm ab (d.trans l)
    refine ⟨r,fun _ _ => rfl,⟨h.2.1,?_⟩,h.1,fun _ k u => (u k).elim⟩
    rintro _ ⟨i,k,rfl⟩
    exact h.2.2 i k
  have k := c.sub j le_rfl
  refine f.finish _ (c.known _ le_rfl).1 _ (k ha) _ (k hb) a b ab d _ (k hp) r h.1 h.2.1 ?_
  intro s e
  have s' := h.below f.down e
  obtain ⟨t,v,N,g⟩ := f.expand c _ ha a ⟨ab.trans d,l⟩ _ _ s'
  obtain ⟨u,w,q,z,o,y⟩ := solve _ _ g (s'.below f.down v)
  refine ⟨u,w.trans v,q,z,o,?_⟩
  rintro _ ⟨i,m,rfl⟩
  exact (g.grows i m).2 _ _ (y _ ⟨i,m,rfl⟩)

end Outer

end
end PaperII.Towers
