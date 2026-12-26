import PaperII.CHFirstEntries
/-! # Compiling tests over mixed ground and Boolean-valued pools -/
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


open Continuum.Language (Matrix)
open Moore.Bounded (Test)

variable [Nonempty P]

def forallB (x : Obj P) (f : Obj P → Value P) :=
  ⨅ i : x.type, (x.bval i)ᶜ ⊔ f (x.func i)

def someB (x : Obj P) (f : Obj P → Value P) :=
  ⨆ i : x.type, (x.bval i) ⊓ f (x.func i)

def raw (v : ℕ → Obj P) : Test → Value P
  | .ordinal i => truth (Matrix.ordinal i) v
  | .eq i j => v i =ᴮ v j
  | .lt i j => v i ∈ᴮ v j
  | .has r i js => tuple (v i) (js.map v) ∈ᴮ v r
  | .neg t => (raw v t)ᶜ
  | .and t u => raw v t ⊓ raw v u
  | .or t u => raw v t ⊔ raw v u
  | .imp t u => implies (raw v t) (raw v u)
  | .iff t u => agree (raw v t) (raw v u)
  | .all a i t => forallB (v a) fun x => raw (Function.update v i x) t
  | .ex a i t => someB (v a) fun x => raw (Function.update v i x) t

theorem raw_eq {α : Type} (s : ℕ → α) (v : α → Obj P) (t : Test) :
    truth (t.compile s) v = raw (v ∘ s) t := by
  have bump {α : Type} (s : ℕ → α) (v : α → Obj P) (i : ℕ) (x : Obj P) :
      Language.Matrix.add v x ∘ Function.update (some ∘ s) i none = Function.update (v ∘ s) i x := by
    funext j
    by_cases h : j = i <;> simp [h]
  induction t generalizing α with
  | ordinal i => rw [Test.compile,raw,truth_ordinal,truth_ordinal]; rfl
  | eq i j => rw [Test.compile,raw,truth]; rfl
  | lt i j => rw [Test.compile,raw,truth]; rfl
  | has r i js => rw [Test.compile,raw,member_ok,List.map_map]; rfl
  | neg t ih => rw [Test.compile,truth,raw,ih]
  | and t u ih jh => rw [Test.compile,truth,raw,ih,jh]
  | or t u ih jh => rw [Test.compile,truth_or,raw,ih,jh]
  | imp t u ih jh => rw [Test.compile,truth_imp,raw,ih,jh]; rfl
  | iff t u ih jh => rw [Test.compile,truth,truth_imp,truth_imp,raw,ih,jh]; rfl
  | all a i t ih =>
    rw [Test.compile,all_truth,raw,forallB]
    simp only [ih,bump,Function.comp_apply,_root_.imp]
  | ex a i t ih =>
    rw [Test.compile,Matrix.ex,truth,all_truth,raw,someB]
    simp only [truth,_root_.imp,compl_iInf,compl_sup,compl_compl,ih,bump,Function.comp_apply]

theorem forallB_family {X : Type} (g : X → Obj P) (f : Obj P → Value P) :
    forallB (family g) f = ⨅ i, f (g i) := by
  simp only [forallB,family,bSet.bval,bSet.func,compl_top,bot_sup_eq]
  rfl

theorem someB_family {X : Type} (g : X → Obj P) (f : Obj P → Value P) :
    someB (family g) f = ⨆ i, f (g i) := by
  simp only [someB,family,bSet.bval,bSet.func,top_inf_eq]
  rfl

theorem forallB_ground (a : O) (f : Obj P → Value P) :
    forallB (ground P a) f = allO a (fun i => f (ground P i)) := by
  rw [ground_eq,forallB_family]
  rfl

theorem someB_ground (a : O) (f : Obj P → Value P) :
    someB (ground P a) f = exO a (fun i => f (ground P i)) := by
  rw [ground_eq,someB_family]
  rfl

end
end PaperII.CHFirst
