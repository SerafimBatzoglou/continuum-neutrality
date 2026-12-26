import PaperII.CHFirstReading
/-! # Transporting the actual universal inputs to the two-step order -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Branches Moore.PsiBool Neutral Neutral.Long
open Neutral.ListStep.Prefix Continuum Ordinal Set
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Cardinal
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {D : Input P} {K : Cuts a b c} {e : Mix.Coding (D.task K).system E}


variable [Nonempty P]
open Moore.Bounded (Test)
open Continuum.Language (Matrix)

namespace Fiber

def extn (e : Mix.Coding (D.task K).system E) : Extension P (Fiber e) where
  send := lift e
  proj := base
  mono _ _ := base_le
  lift u q h := ⟨u.shift q,shift_le h,rfl⟩
  le _ _ := ⟨base_le,fun h => e.law.empty h⟩

omit [Nonempty P] in
theorem high {t : P} (h : ∀ p, p ≤ t) (p : Fiber e) : p ≤ lift e t :=
  e.law.empty (h _)

end Fiber

namespace PassUp
variable {θ : Long.K} (big : ℵ₁ < θ) {t : P} (top : ∀ p, p ≤ t)
    (e : Mix.Coding (D.task K).system E)

def rise (x : SmallName θ P) := (x.map (Fiber.lift e)).interpretation

theorem iff_at {α : Type} (f : Language.Matrix α) (v : α → SmallName θ P) (p : Fiber e) :
    (truth f (rise e ∘ v)).atCond p ↔ (truth f (SmallName.interpretation ∘ v)).atCond p.base := by
  rw [check_value]
  exact (check_value f (SmallName.map (Fiber.lift e) ∘ v) p).trans ((Fiber.extn e).check_iff f v p)

include top in
theorem ord (d : O) (m : d ≤ ω₁) :
    rise e (ordName big t d m) = ground _ d := by
  rw [rise,ord_map,ord_eq big (Fiber.high top)]

include top big in
theorem key (x : SmallName θ P) (i : I) (p : Fiber e) :
    (ground _ (lv i) ∈ᴮ rise e x).atCond p ↔ (trace x.interpretation [lv i]).atCond p.base := by
  let v : Bool → SmallName θ P := fun b => if b then x else ordName big t (lv i) (lv_lt i).le
  have h := iff_at e (.mem false true) v p
  change (rise e (ordName big t (lv i) (lv_lt i).le) ∈ᴮ rise e x).atCond p ↔
    ((ordName big t (lv i) (lv_lt i).le).interpretation ∈ᴮ x.interpretation).atCond p.base at h
  rw [ord big top,ord_eq big top] at h
  exact h

include top big in
theorem table (x : SmallName θ P) (p : Fiber e) (d n y : O)
    (hd : d < ω₁) (hn : n < ω) (hy : y < ω₁) :
    (trace (rise e x) [d,n,y]).atCond p ↔ (trace x.interpretation [d,n,y]).atCond p.base := by
  let v : ℕ → SmallName θ P
    | 0 => x
    | 1 => ordName big t d hd.le
    | 2 => ordName big t n (hn.trans Syntax.small_omega).le
    | _ => ordName big t y hy.le
  have h := iff_at e (Bounded.member 0 1 [2,3]) v p
  simp only [member_ok,v,List.map_cons,List.map_nil,Function.comp_apply,ord big top,ord_eq big top] at h
  exact h

theorem admissible_at {f : ℕ → Obj P} (h : ∀ i, base i → f i = ground _ (values 0 0 0 i)) :
    truth (Bounded.guard.compile id) f = admissible (trace (f 5)) := by
  let g : Data P := fun i => trace (f i)
  have s : Sync (Order.succ ω₁) base (values 0 0 0) g (f ∘ id) := by
    refine ⟨h,?_,fun _ _ _ _ _ _ _ => rfl⟩
    intro i m
    simp only [base,decide_eq_true_eq] at m
    have u : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    apply Order.lt_succ_iff.mpr
    rcases u with rfl|rfl|rfl|rfl|rfl
    · exact le_rfl
    · exact Syntax.small_omega.le
    all_goals exact bot_le
  rw [PsiBool.compile guard_typed s,guard_eq]

include big top in
theorem guard (x : SmallName θ P) (p : Fiber e) (h : (admissible (trace (rise e x))).atCond p) :
    (admissible (trace x.interpretation)).atCond p.base := by
  have z (i : ℕ) : values 0 0 0 i ≤ ω₁ := by
    unfold PsiBool.values
    split <;> first | exact le_rfl | exact Syntax.small_omega.le | exact bot_le
  let v : ℕ → SmallName θ P := fun i => if i = 5 then x else ordName big t _ (z i)
  have m := iff_at e (Bounded.guard.compile id) v p
  have q (i) (l : base i) : v i = ordName big t _ (z i) :=
    ite_eq_right (ne_of_lt (of_decide_eq_true l))
  rw [admissible_at (fun i l => by rw [Function.comp_apply,q i l,ord big top]),
    admissible_at (fun i l => by rw [Function.comp_apply,q i l,ord_eq big top])] at m
  exact m.mp h

include big top in
theorem projects (u : Option ACode.U → SmallName θ P)
    (e : Mix.Coding ((Input.readInput u).task K).system E) :
    ReadingData.Projects (Input.readInput u) e (rise e ∘ u) := by
  refine ⟨key big top e (u (some 1)),?_⟩
  intro p m d n x hd hn hx q l
  have g := guard big top e (u (some 0)) p m
  have h := Input.readInput_spec u p.base g d n x hd hn hx q.base (Fiber.base_le l)
  exact (table big top e (u (some 0)) q d n x hd hn hx).trans h

end PassUp
end
end PaperII.CHFirst
