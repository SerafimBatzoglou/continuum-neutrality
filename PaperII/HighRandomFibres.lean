import PaperII.HighRandomHulls

/-! # Reading Boolean terms as measurable events in generic fibres -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
open Moore Moore.Reading Moore.PsiBool DBool
variable {D : Data (Cond P X)} {v w : Value (Cond P X)} {J : Type}
    {α β : Set I} {i j : I} (t : Local.Traces P)

variable {N k : ℕ} {E : Value (Cond P X)}

abbrev JointPoint (P X : Type) := Point P × (X → Bool)

def fibre (G : Point P) (A : Set (JointPoint P X)) : Set (X → Bool) :=
  (Prod.mk G) ⁻¹' A

variable {A B : Set (JointPoint P X)} {C : Set (Set (JointPoint P X))}

def Draw (p : P) (v : Value (Cond P X)) (A : Set (JointPoint P X)) :=
  ∀ᶠ G in generic p, Random.Represents (val t v G) (fibre G A)

def spot (v : Value (Cond P X)) : Set (JointPoint P X) :=
  {z | z.2 ∈ (Random.realize (val t v z.1)).choose}

theorem drawn (v : Value (Cond P X)) (p : P) : Draw t p v (spot t v) :=
  Eventually.of_forall fun G => (Random.realize (val t v G)).choose_spec

namespace Draw
variable {t}

theorem down (h : Draw t p v A) (l : q ≤ p) : Draw t q v A := h.filter_mono (generic_mono l)

theorem bot : Draw t p (⊥ : Value (Cond P X)) ∅ := by
  filter_upwards [(depicts t _).eq t (Depicts.bot (X := X)) p] with G e
  rw [e]
  exact Random.Represents.bot _

theorem compl (h : Draw t p v A) : Draw t p vᶜ Aᶜ := by
  filter_upwards [h,(depicts t _).eq t ((depicts t v).compl t) p] with G r e
  rw [e]
  exact r.compl

theorem inf (h : Draw t p v A) (b : Draw t p w B) : Draw t p (v ⊓ w) (A ∩ B) := by
  filter_upwards [h,b,(depicts t _).eq t ((depicts t v).inf (depicts t w)) p] with G r s e
  rw [e]
  exact r.inf s

theorem sup (h : Draw t p v A) (b : Draw t p w B) : Draw t p (v ⊔ w) (A ∪ B) := by
  simpa only [compl_inf,compl_inter,compl_compl] using (h.compl.inf b.compl).compl

theorem all [Countable J] {V : J → Value (Cond P X)} {S : J → Set (JointPoint P X)}
    (h : ∀ j, Draw t p (V j) (S j)) : Draw t p (⨅ j, V j) (⋂ j, S j) := by
  filter_upwards [eventually_countable_forall.mpr h,(depicts t _).eq t
    (Depicts.all (fun j => depicts t (V j))) p] with G r e
  rw [e,fibre,preimage_iInter]
  exact Random.Represents.all (fun j => r j)

theorem some [Countable J] {V : J → Value (Cond P X)} {S : J → Set (JointPoint P X)}
    (h : ∀ j, Draw t p (V j) (S j)) : Draw t p (⨆ j, V j) (⋃ j, S j) := by
  simpa only [compl_iInf,compl_iInter,compl_compl] using (all (fun j => (h j).compl)).compl

end Draw

@[instance_reducible] def earlier (p : P) (D : Data (Cond P X)) (α : Set I) : MeasurableSpace (JointPoint P X) where
  MeasurableSet' A := ∃ v, Prior D α v ∧ Draw t p v A
  measurableSet_empty := ⟨_,Prior.bot,Draw.bot⟩
  measurableSet_compl _ h := by
    obtain ⟨v,k,l⟩ := h
    exact ⟨_,k.compl,l.compl⟩
  measurableSet_iUnion _ h := by
    choose V k l using h
    exact ⟨_,Prior.some k,Draw.some l⟩

theorem earlier_mono (l : α ⊆ β) : earlier t p D α ≤ earlier t p D β := by
  rintro A ⟨v,k,h⟩
  exact ⟨v,k.mono l,h⟩

theorem prior_spot (h : Prior D α v) : MeasurableSet[earlier t p D α] (spot t v) :=
  ⟨v,h,drawn t v p⟩

theorem draw_prior (h : MeasurableSet[earlier t p D α] A) :
    ∃ v, Prior D α v ∧ Draw t p v A := h

def patch (u : Cond P X) : Set (JointPoint P X) :=
  {z | z.2 ∈ (Random.realize (HighRandom.eval u.event z.1)).choose}

theorem patch_rep (u : Cond P X) (G : Point P) :
    Random.Represents (HighRandom.eval u.event G) (fibre G (patch u)) :=
  (Random.realize _).choose_spec

def Holds (u : Cond P X) (R : JointPoint P X → Prop) :=
  ∀ᶠ G in generic u.stem, ∀ᵐ x ∂Random.cube X, (G,x) ∈ patch u → R (G,x)

variable {u : Cond P X} {t}

theorem Draw.at_iff (h : Draw t u.stem v A) :
    v.atCond u ↔ Holds u (· ∈ A) := by
  rw [(depicts t v).at_iff]
  exact ⟨fun e => (e.and h).mono fun G i => ((patch_rep u G).le i.2).mp i.1,
    fun e => (Filter.Eventually.and e h).mono fun G i => ((patch_rep u G).le i.2).mpr i.1⟩

theorem Draw.agree (h : Draw t p v A) (b : Draw t p w B) :
    Draw t p (PsiBool.agree v w) {z | z ∈ A ↔ z ∈ B} := by
  have eq : {z | z ∈ A ↔ z ∈ B} = (Aᶜ ∪ B) ∩ (Bᶜ ∪ A) := by ext; simp;tauto
  rw [eq]
  exact (h.compl.sup b).inf (b.compl.sup h)

end
end PaperII.HighRandom
