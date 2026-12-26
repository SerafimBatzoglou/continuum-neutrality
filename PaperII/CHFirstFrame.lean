import PaperII.CHFirstGoal

/-! # Countable expansions preserving all earlier small parameters -/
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
variable {e}
open HighPath.Tag
open Neutral.ListStep

structure Frame (e : Mix.Coding T.system E) where
  m : Marks e
  S : Scale Unit a b c
  C : Code c.ToType (World e)
  j : Small ↪ Option E
  h : Option E × Small ↪ Option E
  beta : O
  low : beta < a
  code : (P ⊕ Set P ⊕ Small) ↪ c.ToType
  bound : ∀ x, (code x).toOrd.val < beta

namespace Frame
variable (R : Frame e) {M N : Set (World e)} {A B : Set c.ToType}

def hull (M : Set (World e)) (A : Set c.ToType) := R.C.expand M A

def read (f : PT Unit c) : Reader c.ToType (World e) := fun l => R.m (f l ())

def terms (M : Set (World e)) := (R.C ∘ R.read) ⁻¹' M

def pts (M : Set (World e)) (A : Set c.ToType) := Eval (R.terms M) A ()

theorem terms_inj : Function.Injective (R.C ∘ R.read) := by
  apply R.C.injective.comp
  intro f g k
  funext l p
  cases p
  exact R.m.injective (congrFun k l)

theorem terms_small (m : M.Countable) : (R.terms M).Countable := m.preimage R.terms_inj

theorem terms_mono (s : M ⊆ N) : R.terms M ⊆ R.terms N := preimage_mono s

def witness : P ⊕ Set P ⊕ Small → World e
  | .inl p => HighPath.Tag.past p
  | .inr (.inl d) => before d
  | .inr (.inr z) => after (output R.j z)

theorem witness_inj [Nonempty P] : Function.Injective R.witness := by
  rintro (p|d|z) (q|s|w) h <;> simp [witness] at h ⊢
  · exact h
  · exact h
  exact output_inj R.j (HighPath.Tag.after.inj h)

def Same (M : Set (World e)) (A : Set c.ToType) :=
  ∀ x ∈ R.pts M A, x.toOrd.val < R.beta → R.m x ∈ M

structure Good (M : Set (World e)) : Prop where
  closed : R.S.Closed (R.terms M) ∅
  basis : Basis (R.terms M)
  beta : ∀ E, HasPoint (R.pts M E) R.beta
  pts : ∀ E, R.pts M E = R.m.points (R.hull M E)
  sub : ∀ E, M ⊆ R.hull M E
  nil : R.hull M ∅ ⊆ M
  convert : ∀ E, ∀ x, R.witness x ∈ R.hull M E → R.code x ∈ R.pts M E
  recover : ∀ x, R.m (R.code x) ∈ M → R.witness x ∈ M

variable {R}

theorem Good.clear (m : R.Good M) : R.Same M ∅ :=
  fun x h _ => m.nil (show x ∈ R.m.points (R.hull M ∅) from m.pts _ ▸ h)

theorem Good.stay (m : R.Good M) (s : R.Same M A) (x) (k : R.witness x ∈ R.hull M A) :
    R.witness x ∈ M :=
  m.recover x (s _ (m.convert A x k) (R.bound _))

theorem Good.met (m : R.Good M) (s : R.Same M A) {p : P} (k : Met M p) :
    Met (R.hull M A) p := by
  intro d h u
  obtain ⟨x,l,n,b⟩ := k _ (m.stay s (.inr (.inl d)) h) u
  exact ⟨x,m.sub A l,n,b⟩

variable (R)

theorem closed_often : Often fun M => R.S.Closed (R.terms M) ∅ := by
  let f := R.C ∘ R.read
  have a := visit R.terms_inj fun x => Often.count fun i =>
    Often.count fun t => Often.include_one (f (R.S.rev i x t))
  have b := visit R.terms_inj fun x => Often.count fun i =>
    Often.count fun j => Often.count fun t => Often.include_one (f (R.S.floor i j x t))
  have c := visit R.terms_inj fun x => Often.count fun i =>
    Often.count fun t => Often.include_one (f (R.S.below i x t))
  exact (a.and (b.and c)).mono fun _ h => ⟨fun _ _ k => k.elim,
    fun i x l => h.1 x l i, fun i j x l => h.2.1 x l i j, fun i x l => h.2.2 x l i⟩

theorem good_often [Nonempty P] : Often (R.Good) := by
  let _ : Nonempty (World e) := ⟨HighPath.Tag.past (Classical.arbitrary P)⟩
  let b : c.ToType := ToType.mk ⟨R.beta,R.low.trans_le R.S.cuts.a_le⟩
  have : Nonempty c.ToType := ⟨b⟩
  let identity : PT Unit c := fun l _ => l.headD b
  let const : PT Unit c := fun _ _ => b
  let decode (f : Reader c.ToType (World e)) : PT Unit c :=
    fun l _ => Function.invFun R.m (f l)
  have id := Often.include_one (R.C (R.read identity))
  have co := Often.include_one (R.C (R.read const))
  have de := visit R.C.injective fun f => Often.include_one (R.C (R.read (decode f)))
  have sub := Often.in_set fun x => Often.include_one (R.C (fun _ => x))
  have nil := visit R.C.injective fun f => Often.include_one (f [])
  have cv := R.C.inherits (visit R.witness_inj fun x => Often.include_one (R.m (R.code x)))
  have lv := visit (R.m.injective.comp R.code.injective) fun x => Often.include_one (R.witness x)
  refine (R.closed_often.and (id.and (co.and (de.and (sub.and (nil.and (cv.and lv))))))).mono ?_
  rintro M ⟨closed,i,k,d,u,n,v,h⟩
  have eq (E) : R.pts M E = R.m.points (R.hull M E) := by
    apply Subset.antisymm
    · rintro x ⟨f,j,l,w,r⟩
      exact ⟨R.read f,j,l,w,congrArg _ (r () le_rfl)⟩
    intro x p
    obtain ⟨f,j,l,w,r⟩ := p
    exact ⟨decode f,d f j,l,w,fun _ _ => by
      unfold decode
      rw [r,Function.leftInverse_invFun R.m.injective]⟩
  refine ⟨closed,fun _ _ x y => ⟨identity,i,[x],by simpa [Uses] using y,fun _ _ => rfl⟩,
    fun _ => ⟨b,⟨const,k,[],by simp [Uses],fun _ _ => rfl⟩,by simp [b,ToType.toOrd]⟩,
    eq,fun _ x y => ⟨_,u x y,[],by simp [Uses],rfl⟩,?_,?_,h⟩
  · rintro _ ⟨f,j,l,w,rfl⟩
    cases l with
    | nil => exact n f j
    | cons x l => exact (w x (List.mem_cons_self ..)).elim
  intro E x a
  obtain ⟨f,j,l,w,r⟩ := a
  have c := v {x | x ∈ l} l.finite_toSet.countable x ⟨f,j,l,fun _ h => h,r⟩
  rw [eq]
  exact Code.mono _ Subset.rfl (show {x | x ∈ l} ⊆ E from w) c

end Frame

end
end PaperII.CHFirst
