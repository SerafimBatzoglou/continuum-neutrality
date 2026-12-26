import PaperII.CHSecondSync
import Neutral.Widths

/-! # Extracting a small address from the guarded matrix -/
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

open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (env)
open scoped Flypitch bSet
variable {Q : Type} [Preorder Q] {θ : Cardinal.{0}} {A : Address} {r : Q}

variable [Nonempty P] {u : Tuple θ P}

def omega (u : Tuple θ P) := (u none).interpretation =ᴮ ground P ω

def guard (u : Tuple θ P) := truth (BCode.guardB.compile BCode.slot) (raw u)

structure Read (u : Tuple θ P) (p : P) (A : Address) : Prop where
  size : A.c < θ.ord
  first : (omega u).atCond p
  c : ((u (some 2)).interpretation =ᴮ ground P A.c).atCond p
  a : ((u (some 3)).interpretation =ᴮ ground P A.a).atCond p
  b : ((u (some 4)).interpretation =ᴮ ground P A.b).atCond p
  ok : (admissible (inputs u 5)).atCond p
  rows : (filtration (inputs u) A.a A.b A.c).atCond p

theorem Read.down (h : Read u p A) (k : q ≤ p) : Read u q A :=
  ⟨h.size,Value.down _ k h.first,Value.down _ k h.c,Value.down _ k h.a,
    Value.down _ k h.b,Value.down _ k h.ok,Value.down _ k h.rows⟩

theorem Read.unique {B : Address} (h : Read u p A) (k : Read u p B) : A = B := by
  have m {x : Obj P} {d e : O} (a : (x =ᴮ ground P d).atCond p)
      (b : (x =ᴮ ground P e).atCond p) : d = e := by
    have y := eq_trans (eq_flip a) b
    rw [ground_eq_val] at y
    exact y
  have a := m h.a k.a
  have b := m h.b k.b
  have c := m h.c k.c
  cases A; cases B
  congr

theorem norm_eq (o : (omega u).atCond p)
    (e : ((u (some 2)).interpretation =ᴮ ground P A.c).atCond p)
    (d : ((u (some 3)).interpretation =ᴮ ground P A.a).atCond p)
    (f : ((u (some 4)).interpretation =ᴮ ground P A.b).atCond p) :
    ∀ i, ((u i).interpretation =ᴮ norm u A i).atCond p := by
  rintro (_|i)
  · exact o
  fin_cases i <;> first | exact eq_refl _ _ | exact e | exact d | exact f

theorem gate (o : (omega u).atCond p) (g : (guard u).atCond p)
    (size : A.c < θ.ord)
    (e : ((u (some 2)).interpretation =ᴮ ground P A.c).atCond p)
    (d : ((u (some 3)).interpretation =ᴮ ground P A.a).atCond p)
    (f : ((u (some 4)).interpretation =ᴮ ground P A.b).atCond p) : Read u p A := by
  have z : (truth (BCode.guardB.compile BCode.slot) (initial u A)).atCond p := by
    apply truth_subst _ g
    rintro (_|(i|i))
    · exact eq_refl _ _
    · exact norm_eq o e d f i
    exact eq_refl _ _
  rw [compile typedGuard (pre_sync u A),BCode.guardB,eval,guard_eq,eval,eval,
    filtration_eq] at z
  exact ⟨size,o,e,d,f,z.1,z.2.2.1⟩

theorem small_ordinal (big : ℵ₁ < θ) (sz : #P < θ) {x : Obj P} (ord : (ordinalValue x).atCond p)
    (s : (inside x).atCond p) : ∃ q ≤ p, ∃ c < θ.ord, (x =ᴮ ground P c).atCond q := by
  let κ := max ℵ₁ #P
  have inf : ℵ₀ ≤ κ := aleph0_lt_aleph_one.le.trans (le_max_left _ _)
  have b : AntichainBound κ P := fun a _ => (mk_set_le a).trans (le_max_right _ _)
  have t : (x ∈ᴮ domain κ P).atCond p := by
    rw [← small_eq inf b.collects]
    exact FiniteHeight.Template.Boolean.small_mono (le_max_left _ _) p s
  obtain ⟨q,k,c,v,l⟩ := (mem_ground ..).mp (small_ord inf b.collects x
    ((ordinal_iff ..).mp ord) t) p le_rfl
  exact ⟨q,k,c,v.trans_le (ord_le_ord.mpr (Order.succ_le_of_lt (max_lt big sz))),l⟩

theorem unroll (g : (guard u).atCond p) :
    (ordinalValue (u (some 2)).interpretation).atCond p ∧
    (ground P ω₁ ∈ᴮ (u (some 3)).interpretation).atCond p ∧
    ((u (some 3)).interpretation ∈ᴮ (u (some 4)).interpretation).atCond p ∧
    ((u (some 4)).interpretation ∈ᴮ (u (some 2)).interpretation).atCond p := by
  have h : (truth (Bounded.address.compile BCode.slot) (raw u)).atCond p := g.2.1
  rw [Bounded.address,Bounded.Test.compile,truth,Bounded.Test.compile,truth_ordinal] at h
  exact ⟨h.1,h.2.2.2⟩

theorem extract (big : ℵ₁ < θ) (sz : #P < θ) (ready : Ready BCode.b u)
    (o : (omega u).atCond p) (g : (guard u).atCond p) :
    ∃ q ≤ p, ∃ A, Read u q A := by
  obtain ⟨n,l,m,w⟩ := unroll g
  obtain ⟨q,d,c,hc,ec⟩ := small_ordinal big sz n (ready (some (2 : BCode.U)) p)
  obtain ⟨r,i,b,hb,eb⟩ := (mem_ground ..).mp (mem_subst (eq_refl _ _) ec (Value.down _ d w)) q le_rfl
  obtain ⟨s,j,a,ha,ea⟩ := (mem_ground ..).mp (mem_subst (eq_refl _ _) eb
    (Value.down _ (i.trans d) m)) r le_rfl
  have k := j.trans (i.trans d)
  have u' := mem_subst (eq_refl _ _) ea (Value.down _ k l)
  rw [ground_lt_val] at u'
  let A : Address := ⟨a,b,c,u',ha,hb⟩
  exact ⟨s,k,A,gate (Value.down _ k o) (Value.down _ k g) hc
    (Value.down _ (j.trans i) ec) ea (Value.down _ j eb)⟩

def request (u : Tuple θ P) : Request P where
  data := inputs u
  N := UBool.inputsOf (schedule_ladder (fun d n x => inputs u 5 [d,n,x])).choose_spec.1 (inputs u)
  on := Read u
  down l h := h.down l
  unique h k := h.unique k
  rows h := h.rows

theorem decodes (u : Tuple θ P) : (request u).Decodes := by
  intro p A g δ m y e
  let t := fun d n x => inputs u 5 [d,n,x]
  have a : (admissible (tab t)).atCond p := (show Read u p A from g).ok
  have k := (schedule_ladder t).choose_spec
  exact UBool.at_entry k.1 (comparisons_stable a (k.2 _ a)) le_rfl m e

end Filter

end
end PaperII.CHSecond
