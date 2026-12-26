import PaperII.TowerStep

/-! # Totality by common lifts and tower extension

At each cut a filter is chosen inside the first countable model.
A history H describes additional model requirements which are met
by the actual lower bound. Each successor appends an interval of
requirements. At limits we use one history majorizing the sequence.
The master and the lift both use a single plan chosen before r.
-/
namespace PaperII.Towers
open Set Neutral.Long PaperII.HighPath
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

abbrev order (W : Run L) (A : Set (Stage θ)) : Preorder (Whole L) where
  le := Le W A
  le_refl := Le.self W A
  le_trans _ _ _ := Le.trans

structure Hull (W : Run L) where
  plans : Set (Whole L)
  dense : Set (Set (Whole L))
  times : Set (Stage θ)
  spans : Set (Set (Stage θ))
  closed : HighPath.Closed W plans dense times spans
  empty : ∅ ∈ spans
  successors : ∀ i ∈ times, Iic i ∈ spans

namespace Hull
variable {m : Hull W} {G H : Set (Whole L)}

def Filter (m : Hull W) (A : Set (Stage θ)) (G : Set (Whole L)) :=
  Meets (order W A) m.plans m.dense G

def Bounds (W : Run L) (A : Set (Stage θ)) (G : Set (Whole L)) (r : Whole L) :=
  ∀ p ∈ G, Le W A r p

theorem Filter.next (g : m.Filter A G) (k : p ∈ G) (v : Valid W B)
    (a : Lower A) (b : Lower B) (l : A ⊆ B) (u : A ∈ m.spans) (w : B ∈ m.spans)
    {D : Set (Whole L)} (d : D ∈ m.dense) (f : Dense W B D) :
    ∃ x ∈ G, x ∈ D ∧ Le W B x p := by
  obtain ⟨y,j,t⟩ := g.hits _ (m.closed.push _ u _ w _ (g.sub k) _ d) (by
    intro x
    obtain ⟨z,e,h⟩ := project_dense v a b l f p x
    exact ⟨z,h,e⟩)
  obtain ⟨s,_,z,h⟩ := g.directed p k y j
  exact ⟨y,j,(t.resolve_left (fun bad => bad ⟨s,h,z⟩)).2,
    (t.resolve_left (fun bad => bad ⟨s,h,z⟩)).1⟩

/-- A countable sequence of extensions has a common continuation.
There is no uniform bound on how long a history can be. -/
structure Context (m : Hull W) (B : Set (Stage θ)) (X : Type) [Preorder X] where
  knows : X → Set (Whole L)
  base : ∀ x, m.plans ⊆ knows x
  add : ∀ x p, ∃ y, x ≤ y ∧ p ∈ knows y
  larger : Monotone knows
  limit : ∀ f : ℕ → X, Monotone f → ∃ x, ∀ n, f n ≤ x
  master : X → X → Set (Stage θ) → Whole L → Prop
  split : ∀ x y z, x ≤ y → y ≤ z → ∀ A r, master x z A r →
    master x y A r ∧ master y z A r
  start : ∀ x y, x ≤ y → ∀ r, master x y ∅ r
  upgrade : ∀ x y, x ≤ y → ∀ A ∈ m.spans, ∀ C ∈ m.spans,
    Lower A → Lower C → A ⊆ C → C ⊆ B →
    ∀ p ∈ knows x, ∃ q, ∀ r, master x y A r → Le W A r p →
      master x y C (paste A r q) ∧ Le W C (paste A r q) (paste A r p)
  step : ∀ i ∈ m.times, i ∈ B → ∀ G, m.Filter (Iio i) G →
    ∀ p ∈ G, ∀ x, ∃ y, x ≤ y ∧ ∃ J, m.Filter (Iic i) J ∧ p ∈ J ∧ ∃ q,
      ∀ r, Bounds W (Iio i) G r → master x y (Iio i) r →
        Bounds W (Iic i) J (paste (Iio i) r q)

variable {X : Type} [Preorder X] {D : Set (Stage θ)} (s : Context m D X)

/-- From an old generic filter to a new one, with one lower-bound
construction independent of the particular tower master. -/
def Reach (C : Set (Stage θ)) :=
  ∀ A ∈ m.spans, Lower A → A ⊆ C →
  ∀ G, m.Filter A G → ∀ p ∈ G, ∀ x : X,
    ∃ y, x ≤ y ∧ ∃ J, m.Filter C J ∧ p ∈ J ∧ ∃ q, q ∈ s.knows y ∧ Agree A p q ∧
      ∀ r, Bounds W A G r → s.master x y A r → Bounds W C J (paste A r q)


namespace Context

variable {s}
theorem same (a : Lower A) (g : m.Filter A G) (k : p ∈ G) (x : X) :
    ∃ y, x ≤ y ∧ ∃ J, m.Filter A J ∧ p ∈ J ∧ ∃ q, q ∈ s.knows y ∧ Agree A p q ∧
      ∀ r, Bounds W A G r → s.master x y A r → Bounds W A J (paste A r q) :=
  ⟨x,le_rfl,G,g,k,p,s.base x (g.sub k),fun _ _ => rfl,
    fun _ u _ _ l => ((paste_agree _ _ _).le W a).trans (u _ l)⟩

theorem Bounds.down {P : Set (Whole L)} (h : Bounds W A P r) (l : Le W A q r) :
    Bounds W A P q := fun _ e => l.trans (h _ e)

theorem improve {x y z : X} (h : y ≤ z) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) (bd : B ⊆ D) (u : A ∈ m.spans) (v : B ∈ m.spans)
    (l : x ≤ y) (j : p ∈ G) (k : q ∈ s.knows y) (e : Agree A p q)
    (t : ∀ r, Bounds W A G r → s.master x y A r → Bounds W B H (paste A r q)) :
    ∃ w, ∀ r, Bounds W A G r → s.master x z A r →
      Bounds W B H (paste A r w) ∧ s.master y z B (paste A r w) := by
  obtain ⟨w,f⟩ := s.upgrade _ _ h _ u _ v a b ab bd q k
  refine ⟨w,?_⟩
  intro r g m
  obtain ⟨a₁,a₂⟩ := s.split _ _ _ l h _ _ m
  obtain ⟨b₁,b₂⟩ := f r a₂ ((g p j).trans (e.le W a))
  exact ⟨Bounds.down (t r g a₁) b₂,b₁⟩

theorem combine (l : A ⊆ B) (r p q w : Whole L) :
    paste A r (paste A p (paste B q w)) = paste B (paste A r q) w := by
  apply Plan.ext
  funext j
  by_cases d : j ∈ A
  · simp [paste,d,l d]
  simp [paste,d]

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
    exact same f g k x
  have u := before_missing f h
  obtain ⟨y,b,J,e,t,q,c,o,j⟩ := ih A a f u G g p k x
  obtain ⟨z,r,H,n,m',w,k'⟩ := s.step _ ii (d (mem_Iic.mpr le_rfl)) J e _ t y
  obtain ⟨v,sup⟩ := improve r f (lower_io _) u (Iio_subset_Iic_self.trans d)
    a (m.closed.known i ii) b k c o j
  obtain ⟨z',zz,keep⟩ := s.add z (paste A p (paste (Iio i) v w))
  refine ⟨z',b.trans (r.trans zz),H,n,m',_,keep,(paste_agree _ _ _).symm,?_⟩
  intro t' h' e'
  rw [combine u]
  obtain ⟨lb,ma⟩ := sup _ h' (s.split _ _ _ (b.trans r) zz _ _ e').1
  exact k' _ lb ma
end Context

end Hull
end
end PaperII.Towers
