import PaperII.TowerSystem

/-! # Uniform extensions

The tail is chosen before the master prefix is given.
Monotonicity on individual coordinates allows replacement of the
base of a name without changing its value in a longer condition. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

def Coded (W : Run L) (D : Set (Stage θ)) :=
  ∀ i ∈ D, ∃ (X : Type) (H : @Mix.System _ X (W.before i))
    (c : @Mix.Coding _ _ (W.before i) H (L i)),
    W i = @Mix.Coding.order _ _ _ (W.before i) H c

theorem Coded.valid (c : Coded W D) : Valid W D := by
  intro i m
  obtain ⟨X,H,t,e⟩ := c i m
  let _ := W.before i
  rw [e]
  exact t.law

theorem Coded.regular (c : Coded W D) : Regular W D := by
  intro i m p q l d
  obtain ⟨_,_,_,e⟩ := c i m
  let _ := W.before i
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

theorem Coded.rebase (c : Coded W D) (m : i ∈ D) (h : (W i).le (p.view i) (q.view i))
    (l : Le W (Iio i) p r) (e : r.val i = q.val i) :
    (W i).le (p.view i) (r.view i) := by
  obtain ⟨_,_,_,eq⟩ := c i m
  let _ := W.before i
  rw [eq] at h ⊢
  refine ⟨l.cut,?_⟩
  unfold Plan.view
  rw [e]
  exact h.2

theorem Coded.paste (c : Coded W D) (d : B ⊆ D) (a : Lower A) (b : Lower B)
    (l : Le W A p r) (u : Le W B p q) : Le W B p (HighPath.paste A r q) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    by_cases k : i ∈ A
    · rw [(paste_agree _ _ _).view a k]
      exact l _ k
    exact c.rebase (d m) (u _ m) (fun j n => ih _ n (b _ m n)) (ite_eq_right k)

def Down (W : Run L) (T : MasterTest L) :=
  ∀ ⦃m A p q⦄, T m A p → Le W A q p → T m A q

def Moves (W : Run L) (T : MasterTest L) (s : Family (Cell L))
    (A B : Set (Stage θ)) (p q : Whole L) :=
  ∀ r, (∀ m ∈ s, T m A r) → Le W A r p →
    (∀ m ∈ s, T m B (paste A r q)) ∧ Le W B (paste A r q) p

def Individual (W : Run L) (T : MasterTest L) (D : Set (Stage θ)) :=
  Often fun m => ∀ A ∈ spans m, ∀ B ∈ spans m, Lower A → Lower B → A ⊆ B → B ⊆ D →
    ∀ p ∈ plans m, ∃ q, Moves W T {m} A B p q

def Coordinate (W : Run L) (T : MasterTest L) (i : Stage θ) :=
  ∃ (ok : Model L → Prop) (K : Knows (Cell L)), Often ok ∧ Suitable K ∧
    ∀ {J : Type} [LinearOrder J] [WellFoundedLT J] [Countable J] [OrderBot J]
      (M : J → Model L), Chain ok K M →
      ∀ p ∈ plans (M ⊥), ∃ q, Moves W T (range M) (Iio i) (Iic i) p q

end
end PaperII.Towers
