import PaperII.CHFirstSemi

/-! # Reading all four ladders as a single small output -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

namespace Quad
variable (a b : O) {c : O} (Y : Set c.ToType) (D : Input P)

def place (a b c : O) (i : Fin 4) : O :=
  if i = 0 then ω₁ else if i = 1 then a else if i = 2 then b else c

def cut (i : Fin 4) := otp Y (place a b c i)

def decode (u : Small) : LadderTable := fun δ n =>
  if h : ∃ i, cut a b Y i = δ then (u h.choose n).toOrd.val else 0

def decides (p : P) (i : Fin 4) (v : ℕ → I) :=
  let d := cut a b Y i
  let f := fun n => (v n).toOrd.val
  StrictMono f ∧ (∀ n, f n < d) ∧ (∀ γ < d, ∃ n, γ ≤ f n) ∧
    ∀ n : ℕ, ∀ x : O, PsiBool.Local p (PsiBool.comparisons D.ladders d n x) (f n < x)

def denseSet := {p | ∃ u : Small, ∀ i, decides a b Y D p i (u i)}

theorem dense (h : Total P) (cnt : Y.Countable) (v : Well a b Y) : Dense (denseSet a b Y D) := by
  let H (i : Fin 4) := {p | ∃ x, decides a b Y D p i x}
  have d (i) : Dense (H i) := by
    intro p
    have e : place a b c i ∈ ({ω₁,a,b,c} : Set O) := by unfold place; split_ifs <;> simp
    have m := Check.otp_countable cnt (place a b c i)
    obtain ⟨q,l,f,t,g,z,w⟩ := D.decide_ladder h p m (v _ e)
    let r := fun n => Check.index (f n)
    have eq : (fun n => (r n).toOrd.val) = f :=
      funext fun n => Check.index_val ((g n).trans m)
    refine ⟨q,l,r,?_⟩
    have ev (n) : (r n).toOrd.val = f n := congrFun eq n
    simp only [decides,ev]
    exact ⟨t,g,z,w⟩
  intro p
  obtain ⟨q,l,w⟩ := together h H d p
  choose u r e using w
  choose f s using r
  exact ⟨q,l,f,fun i => ⟨(s i).1,(s i).2.1,(s i).2.2.1,
    fun n x => ((s i).2.2.2 n x).down (e i)⟩⟩

theorem lock {u : Small} {p : P} (h : ∀ i, decides a b Y D p i (u i)) :
    D.Locked p a b Y (decode a b Y u) := by
  have fixed (i) : D.Fixed p (cut a b Y i) (decode a b Y u) := by
    have a' : ∃ j, cut a b Y j = cut a b Y i := ⟨i,rfl⟩
    have e := h a'.choose
    unfold decides at e
    simp only [a'.choose_spec] at e
    have z : decode a b Y u (cut a b Y i) = fun n => (u a'.choose n).toOrd.val := by
      funext n
      simp only [decode,dite_eq_left a']
    simp only [Input.Fixed,LadderAt,z]
    exact ⟨⟨e.1,e.2.1,e.2.2.1⟩,e.2.2.2⟩
  exact ⟨fixed 0,fixed 1,fixed 2,fixed 3⟩

def read (p : P) : Small :=
  if h : p ∈ denseSet a b Y D then
    (show ∃ u : Small, ∀ i, decides a b Y D p i (u i) from h).choose
  else fun _ _ => ToType.mk ⟨0,omega_pos 1⟩

theorem read_lock {p : P} (h : p ∈ denseSet a b Y D) :
    D.Locked p a b Y (decode a b Y (read a b Y D p)) := by
  unfold read
  rw [dite_eq_left h]
  exact lock _ _ _ _ (show ∃ u : Small, ∀ i, decides a b Y D p i (u i) from h).choose_spec
end Quad

variable (D : Input P) (j : Small ↪ Option E) (Y : Set c.ToType)

def test (D : Input P) (a b : O) {c : O} (Y : Set c.ToType) (j : Small ↪ Option E) :=
  HighPath.Tag.after (P := P) (assigned j (Quad.denseSet a b Y D) (Quad.read a b Y D))

theorem captures [Nonempty P] (h : Total P) (cnt : Y.Countable) (v : Well a b Y)
    {S : Set (HighPath.Tag P (P × Option E))} (sm : S.Countable)
    (k : test D a b Y j ∈ S) {R : P → Prop} (r : ∀ p, R p → master j S p) :
    Captures D a b Y R := by
  let V := {x : Small | after (output (P := P) j x) ∈ S ∧
    ∃ p, D.Locked p a b Y (Quad.decode a b Y x)}
  let C (x : V) := Quad.decode a b Y x.val
  have cnt' : V.Countable := (sm.preimage ((show Function.Injective
    (after (P := P) (Q := P × Option E)) from fun _ _ l => HighPath.Tag.after.inj l).comp
      (output_inj j))).mono fun _ b => b.1
  have l (x : V) : ∃ p, D.Locked p a b Y (C x) := x.property.2
  refine ⟨V,cnt'.to_subtype,C,⟨fun x => (l x).choose_spec.1.1,
    fun x => (l x).choose_spec.2.1.1,fun x => (l x).choose_spec.2.2.1.1,
    fun x => (l x).choose_spec.2.2.2.1⟩,?_⟩
  intro p rp q g
  obtain ⟨u,w,⟨t,f,d⟩,a'⟩ := r p rp _ _ k (Quad.dense a b Y D h cnt v) q g
  have z := Quad.read_lock a b Y D w
  exact ⟨t,f,⟨_,a',u,z⟩,z.down d⟩

end
end PaperII.CHFirst
