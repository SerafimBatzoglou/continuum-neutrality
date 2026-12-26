import PaperII.CHSecondNumbers
import Neutral.Widths

/-! # Building all seven reply graphs over the extended order -/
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

variable {Q : Type} [Preorder Q] {π : Projection Q P} {A : Address} {r : Q}

/-- Pull the input graphs along the stage projection. -/
def reindex (π : Projection Q P) (X : Data P) : Data Q :=
  fun i y => BooleanTest.pull π (X i y)

theorem realizes {D : Diagram A δ} (h : D.Realizes X (π.proj r)) :
    D.Realizes (reindex π X) r :=
  ⟨fun x _ l => h.1 x _ (π.mono l),fun i x _ l => h.2 i x _ (π.mono l)⟩

theorem picked {y : Row δ} (h : Picked X (π.proj r) y) :
    Picked (reindex π X) r y := by
  intro n j s l
  apply Iff.trans _ (h n j _ (π.mono l))
  constructor
  · intro u
    refine all_lv.mpr fun i => ⟨(imp_at ..).mpr ?_,(imp_at ..).mpr ?_⟩
    · intro p k a
      obtain ⟨q,b,e⟩ := π.lift s p k
      exact (imp_at ..).mp (all_lv.mp u i).1 q b (Value.down (X 5 _) e a)
    intro p k a
    apply Value.regular
    intro w b
    obtain ⟨q,d,e⟩ := π.lift s w (b.trans k)
    exact ⟨π.proj q,e,(imp_at ..).mp (all_lv.mp u i).2 q d a⟩
  intro u
  exact all_lv.mpr fun i => ⟨(imp_at ..).mpr fun _ b =>
    (imp_at ..).mp (all_lv.mp u i).1 _ (π.mono b),
    (imp_at ..).mpr fun _ b => (imp_at ..).mp (all_lv.mp u i).2 _ (π.mono b)⟩

namespace Request
variable {R : Request P} {tot : Total P}

/-- Only the comparison signature of the original ladder graph matters. -/
def Decodes (R : Request P) := ∀ p A, R.on p A → ∀ δ, AtLimit δ → ∀ y : Row δ,
    R.N.fixes p y → Picked R.data p y

theorem replies (decode : R.Decodes) (served : (R.task tot).Served π) (a : R.on (π.proj r) A) :
    ∃ Y : Data Q, (eval (join (reindex π R.data) Y) (values A.a A.b A.c) BCode.reply).atCond r := by
  obtain ⟨f,Z,m⟩ := choices served a
  let X := reindex π R.data
  refine ⟨output f Z,?_⟩
  rw [Check.reply_eq]
  change (Check.reply (tables X f Z) A.a A.b A.c).atCond r
  refine ⟨UBool.checked (arithmetic r),total r,all_lv.mpr ?_,all_lv.mpr ?_⟩
  · intro d
    refine (imp_at ..).mpr fun q k h => Value.regular _ ?_
    intro s u
    obtain ⟨t,l,D,e⟩ := (Z d).full s
    have tr := l.trans (u.trans k)
    have lim := Moore.Reading.Check.limit_iff.mp ((Local.limit q d).get h)
    obtain ⟨_,y,w,g,d,b⟩ := m d lim t tr D e
    exact ⟨t,l,writing_at e (picked (decode _ _ (R.down (π.mono tr) a) _ lim _ g)) d b⟩
  intro d
  refine (imp_at ..).mpr fun q k h => Value.regular _ ?_
  intro s u
  obtain ⟨t,l,D,e⟩ := (Z d).full s
  have tr := l.trans (u.trans k)
  have lim := Moore.Reading.Check.limit_iff.mp ((Local.limit q d).get h)
  have v := (m d lim t tr D e).1
  obtain ⟨p,b,i,di,hi⟩ := height (R.rows (R.down (π.mono tr) a))
    ((v.1 _).of D.high) (A.id_eq d)
  obtain ⟨z,g,j⟩ := π.lift t _ b
  exact ⟨z,g.trans l,exO_at (lv_lt D.ν)
    (numbers_at ((Z d).down g e) (realizes (v.down (π.mono g))) di (Value.down (R.data 10 _) j hi))⟩

end Request

end Filter

end
end PaperII.CHSecond
