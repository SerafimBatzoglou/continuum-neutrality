import Neutral.DArit
/-! Extract the part of Moore.PsiDomain that needs only the chain
condition and the second cardinal computation. The CH iteration
does not separate ℵ₂ reals. -/
namespace Neutral.CHDom
open Moore Moore.PsiBool
noncomputable section
open scoped Flypitch bSet
open Cardinal Ordinal
open Continuum (Index Value)
open Continuum.Value (some_at all_at imp_at inf_at)
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Preparation.Batch (Hits)
open Moore.Iteration (Outcome SecondUncountable)
open Continuum.Language (Matrix)
open Moore.PhiTree.Boolean (closed relative env layout)

variable {P : Type} [Preorder P] {θ : Cardinal.{0}} {p : P}


structure Frame (P : Type) [Preorder P] (θ : Cardinal.{0}) : Prop where
  chain : Continuum.ChainCondition θ P
  second : SecondUncountable P θ

variable [Nonempty P]

theorem ambient (o : Frame P θ) (x : Obj P) :
    inside x ≤ x ∈ᴮ domain θ P := by
  have inf := (aleph0_lt_aleph_one.trans o.second.larger).le
  rw [← small_eq inf o.chain.collects]
  exact Continuum.FiniteHeight.Template.Boolean.small_mono o.second.larger.le

theorem box_eq (o : Frame P θ) (x : Obj P) :
    inside x = x ∈ᴮ box θ P := by
  apply Value.ext
  intro p
  rw [raw_member]
  constructor
  · intro h q l
    obtain ⟨r,k,t,e⟩ := (family_mem ..).mp (ambient o x p h) q l
    exact ⟨r,k,t,inside_congr e ((inside x).down (k.trans l) h),e⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,t,m,e⟩ := h q l
    exact ⟨r,k,inside_congr (eq_flip e) m⟩

theorem omega_eq (o : Frame P θ) {α : Type} (v : α → Obj P) (a : α)
    (m : (inside (v a)).atCond p) (h : (truth (Matrix.omega a) v).atCond p) :
    (v a =ᴮ ground P ω).atCond p := by
  classical
  have inf := (aleph0_lt_aleph_one.trans o.second.larger).le
  apply Value.regular
  intro q l
  obtain ⟨s,k,y,u,d⟩ := small_local inf (ambient o _ p m) q l
  let w := Function.update v a y
  have ew : w a = y := Function.update_self ..
  have eq (i : α) : (v i =ᴮ w i).atCond s := by
    by_cases t : i = a
    · rw [t,ew]
      exact d
    · rw [show w i = v i from Function.update_of_ne t _ _]
      exact eq_refl _ _
  have g := truth_subst (Matrix.omega a) (Value.down _ (k.trans l) h) eq
  have pack : Packed θ (w a) := ew.symm ▸ u
  rw [truth_omega w a inf o.chain.collects pack,ew] at g
  exact ⟨s,k,eq_trans d g⟩


variable {U E : Type} [Fintype U] [Fintype E]

theorem relative_eq (o : Frame P θ) (s : Syntax.Sentence U E)
    (v : Fin 2 → Obj P) (d : v 0 = box θ P) (m : v 1 = ground P ω₁) :
    truth (relative s) v = sentence P s := by
  have mem {Y : Type} (x : Y → Obj P) : members (v 0) x = admitted x := by
    simp only [members,admitted,d,box_eq o]
  rw [relative,truth,block,compl_iSup,sentence]
  apply iInf_congr
  intro u
  rw [compl_inf,truth,compl_compl,block,mem]
  apply congrArg ((admitted u)ᶜ ⊔ ·)
  apply iSup_congr
  intro e
  rw [truth_rename,show Sum.elim v u (Sum.inl 0) = v 0 from rfl,mem]
  have eq : Sum.elim (Sum.elim v u) e ∘ layout = env u e := by
    funext i
    rcases i with _|(i|i)
    · exact m
    · rfl
    · rfl
  rw [eq]

theorem closed_eq (o : Frame P θ) (s : Syntax.Sentence U E) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed s) = sentence P s := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P ω₁) _ _ (fun y => mu_level o.second (DVec.cons y DVec.nil) 0)]
  have size (x : Obj P) : small x (ground P ω₁) = x ∈ᴮ box θ P := by
    rw [← box_eq o,inside,ord_aleph]
  rw [select _ _ _ _ (domain_by _ _ size)]
  unfold evalF
  rw [Translate.encode_eq]
  exact relative_eq o s _ rfl rfl


theorem force_iff (o : Frame P θ) {a : Logic.Claim} :
    Boolean.Forces P a ↔ Boolean.Positive (P := P) inside a := by
  rw [Boolean.Forces,closed_eq o,Boolean.iff_top]

theorem combine (o : Frame P θ) {b : Logic.Claim} (h : Boolean.Forces P b)
    (u : Boolean.Forces P Pred.uClaim) : Boolean.Forces P (Logic.second b) :=
  (force_iff o).mpr (((force_iff o).mp h).and ((force_iff o).mp u) |>.left _)

end
end Neutral.CHDom
