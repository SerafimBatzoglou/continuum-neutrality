import Moore.First
import Moore.FilterCode
import Moore.PathCode
import Moore.RankCode

/-!
A single key and a single list of existential slots join the two
decoders. The only remaining argument of this compiler is a bounded
test for the four lookup relations. No free variable denotes a tree.
-/
namespace Moore.Syntax.Decoder
noncomputable section
open Moore.Bounded Moore.Reading.Check
open Continuum.Language Continuum.FiniteHeight

abbrev U := Fin 2
abbrev E := Fin 32
abbrev Free := Unit ⊕ Option U ⊕ E

def slot (i : ℕ) : Free :=
  if i = 0 then .inl ()
  else if i = 1 then .inr (.inl none)
  else if i = 5 then .inr (.inl (some 0))
  else if i = 6 then .inr (.inl (some 1))
  else .inr (.inr ⟨i % 32, Nat.mod_lt _ (by decide)⟩)

def answers (i : Address) (d : H) (r : Witness) (w : PathCheck.Witness)
    (plus times domain order stored edge ranks : H) (k : E) : H :=
  match k.val with
  | 2 => Test.atOrd i.2.2.toOrd.property
  | 3 => Test.atOrd i.1.toOrd.property
  | 4 => Test.atOrd i.2.1.toOrd.property
  | 7 => d
  | 8 => r.node
  | 9 => r.rank
  | 10 => r.mu
  | 11 => r.first
  | 12 => r.second
  | 13 => r.last
  | 14 => r.bit
  | 15 => r.enum
  | 16 => r.scan
  | 17 => plus
  | 18 => times
  | 21 => w.height
  | 22 => w.path
  | 23 => w.pos
  | 24 => w.neg
  | 25 => w.branch
  | 26 => w.color
  | 27 => domain
  | 28 => order
  | 29 => stored
  | 30 => edge
  | 31 => ranks
  | _ => mu

variable (link : Bounded.Test)

def Correct : Prop :=
  ∀ v : Env, v 0 = mu → v 1 = zeroHeight 1 → Ranks.Valid (v 31) →
    (link.eval v ↔ Path.lookup v = PathCheck.lookup (keyOf (v 7)))

def tests : Bounded.Test :=
  .and Arithmetic.check (.and Rank.check (.and link (.and reading Path.check)))

def sentence : Sentence U E :=
  ⟨(Matrix.omega (.inr (.inl none))).imp ((guard.imp (tests link)).compile slot)⟩

theorem eval (u : Option U → H) (e : E → H) :
    (sentence link).matrix.eval mem (env u e) ↔
      (u none = zeroHeight 1 → IsTable (tableOf (u (some 0))) →
        (tests link).eval (env u e ∘ slot)) := by
  unfold sentence
  rw [Matrix.eval_imp,Matrix.eval_omega,omega_iff,Test.compile_ok,Test.eval]
  apply forall_congr'
  intro h
  rw [guard_ok _ rfl h]
  rfl

def inputs (t z : H) : Option U → H :=
  Matrix.add (fun i => if i = 0 then t else z) (zeroHeight 1)

theorem correct (ok : Correct link) : Holds (sentence link) ↔ FixedPsi := by
  rw [PathCheck.fixed_iff]
  constructor
  · intro h t z good
    obtain ⟨e,he⟩ := h (inputs t z)
    let v := env (inputs t z) e ∘ slot
    have ho : v 1 = zeroHeight 1 := rfl
    have hm : v 0 = mu := rfl
    have test : (tests link).eval v := (eval link _ _).mp he rfl good
    simp only [tests,Test.eval] at test
    obtain ⟨ha,hr,hk,hd,hp⟩ := test
    have a := (Arithmetic.check_eval ho).mp ha
    have r := (Rank.check_ok v hm).mp hr
    have k := (ok v hm ho r).mp hk
    obtain ⟨i,_,_,_,read⟩ := (reading_ok v hm ho a).mp hd
    exact ⟨i,v 7,witness v,Path.witness v,read,(Path.check_key v hm ho k).mp hp⟩
  · intro h u
    by_cases good : IsTable (tableOf (u (some 0)))
    · obtain ⟨i,d,r,w,read,write⟩ := h _ (u (some 1)) good
      obtain ⟨p,m,arith⟩ := Reading.Check.Arithmetic.laws_exist
      obtain ⟨g,hg⟩ := Ranks.exists_graph
      obtain ⟨x,y,s,t,f⟩ := Path.fields_onto (PathCheck.lookup (keyOf d))
      let e := answers i d r w p m x y s t g
      let v := env u e ∘ slot
      refine ⟨e,(eval link u e).mpr (fun ho _ => ?_)⟩
      have hv : v 1 = zeroHeight 1 := ho
      have hm : v 0 = mu := rfl
      have a : Arithmetic.Valid v := arith
      have k : Path.lookup v = PathCheck.lookup (keyOf (v 7)) := f
      change (tests link).eval v
      simp only [tests,Test.eval]
      exact ⟨(Arithmetic.check_eval hv).mpr a,(Rank.check_ok v hm).mpr hg,
        (ok v hm hv hg).mpr k,(reading_ok v hm hv a).mpr ⟨i,rfl,rfl,rfl,read⟩,
        (Path.check_key v hm hv k).mpr write⟩
    · exact ⟨fun _ => mu,(eval link _ _).mpr (fun _ x => (good x).elim)⟩
end
end Moore.Syntax.Decoder
