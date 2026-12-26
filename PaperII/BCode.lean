import PaperII.BCodeSyntax
import PaperII.ACode

/-! # The second ALM sentence for good inputs, in the literal Π₂ language -/
namespace Neutral.BCode
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Ordinal Continuum.FiniteHeight Continuum.Language
noncomputable section

abbrev U := Fin 17
abbrev E := Fin 8
abbrev Free := Unit ⊕ Option U ⊕ E

def slot (i : ℕ) : Free :=
  if i = 0 then .inl ()
  else if i = 1 then .inr (.inl none)
  else if h : i < 17 then .inr (.inl (some ⟨i,h⟩))
  else .inr (.inr ⟨(i-17) % 8,Nat.mod_lt _ (by decide)⟩)

def inputs {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
    (t : H) (r : Witness) : Option U → H :=
  Matrix.add (fun i => match i.val with
    | 2 => atOrd hc
    | 3 => atOrd ha
    | 4 => atOrd hb
    | 5 => t
    | 8 => r.node
    | 9 => r.rank
    | 10 => r.mu
    | 11 => r.first
    | 12 => r.second
    | 13 => r.last
    | 14 => r.bit
    | 15 => r.enum
    | 16 => r.scan
    | _ => mu) (zeroHeight 1)

def answers (plus times len bits reals q t : H) (i : E) : H :=
  match i.val with
  | 0 => plus
  | 1 => times
  | 3 => len
  | 4 => bits
  | 5 => reals
  | 6 => q
  | 7 => t
  | _ => mu

abbrev vals (u : Option U → H) (e : E → H) : Env := env u e ∘ slot
def reply : Test := .and Moore.Arithmetic.check (.and Pred.total (.and writing drawing))
def sentence : Sentence U E :=
  ⟨(Matrix.omega (.inr (.inl none))).imp ((guardB.imp reply).compile slot)⟩
def b : Logic.Claim := ⟨sentence⟩

theorem eval (u : Option U → H) (e : E → H) :
    sentence.matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 → guardB.eval (vals u e) → reply.eval (vals u e)) := by
  unfold sentence
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff,Test.compile_ok,Test.eval]
  rfl

theorem reply_ok {a b c : O} (ha : a < ω_ 2) (hb : b < ω_ 2) (hc : c < ω_ 2)
    (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (vc : v 2 = atOrd hc) (va : v 3 = atOrd ha) (vb : v 4 = atOrd hb) :
    reply.eval v ↔ Moore.Arithmetic.Valid v ∧ (∃ len, Pred.Length (v 20) len) ∧
      Letters v ∧ Draw a b ((witness v).graphs hc) hc (Pred.data (v 22)) (v 23) (v 24) := by
  rw [reply,Test.eval,Moore.Arithmetic.check_eval ho,Test.eval,Pred.total_ok v hm ho,
    Test.eval,writing_ok v hm ho]
  exact and_congr_right fun ok => and_congr_right fun _ =>
    and_congr_right fun _ => drawing_ok ha hb hc v hm ho vc va vb ok

theorem b_iff : b.TrueIn ↔ Principle := by
  change Holds sentence ↔ _
  constructor
  · intro h C good a b c hc F valid
    have hb := valid.cuts.2.2.trans hc
    have ha := valid.cuts.2.1.trans hb
    obtain ⟨R,hr,hF⟩ := GoodGraphs.exists_graphs valid
    obtain ⟨r,rfl⟩ := graphs_onto hc R
    obtain ⟨t,ht⟩ := table_onto (table C)
    let u := inputs ha hb hc t r
    obtain ⟨e,he⟩ := h u
    let v := vals u e
    have hg : guardB.eval v := (guardB_ok ha hb hc v rfl rfl rfl rfl rfl).mpr
      ⟨(show IsTable (tableOf t) by rw [ht]; exact good_iff.mpr good),hr⟩
    have ok := (reply_ok ha hb hc v rfl rfl rfl rfl rfl).mp ((eval u e).mp he rfl hg)
    exact read_response v good ht hF hc ok.2
  intro h u
  let w := vals u (fun _ => mu)
  by_cases valid : u none = zeroHeight 1 ∧ guardB.eval w
  · obtain ⟨ho,g⟩ := valid
    obtain ⟨i,hc,ha,hb⟩ := guardB_types w g
    obtain ⟨lad,hR⟩ := (guardB_ok _ _ _ w rfl ho hc ha hb).mp g
    obtain ⟨C,good,ht⟩ := lad.realize
    obtain ⟨F,hF⟩ := hR.rep
    obtain ⟨f,hf⟩ := h C good _ _ _ i.2.2.toOrd.property F hF.1
    obtain ⟨len,t,y,z,q,r,l,eq,ladders,d⟩ := encode_response hF _ hf
    obtain ⟨p,m,ok⟩ := Check.Arithmetic.laws_exist
    let e := answers p m t y z q r
    let v := vals u e
    refine ⟨e,(eval u e).mpr fun _ _ => (reply_ok i.1.toOrd.property
      i.2.1.toOrd.property i.2.2.toOrd.property v rfl ho hc ha hb).mpr
      ⟨ok,⟨len,l⟩,(letters_iff (v := v) good ht.symm l).mpr ?_,d⟩⟩
    rw [← eq] at ladders
    exact ladders
  · exact ⟨fun _ => mu,(eval _ _).mpr fun ho g => (valid ⟨ho,g⟩).elim⟩

theorem prop23 (ha : ACode.a.TrueIn) (hb : b.TrueIn) :
    Cardinal.continuum.{0} = 2 ^ Cardinal.aleph 1 :=
  joint (ACode.psiOne ha) (b_iff.mp hb)

end
end Neutral.BCode
