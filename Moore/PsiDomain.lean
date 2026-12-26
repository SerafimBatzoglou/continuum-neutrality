import Moore.PhiBoolean
import Moore.IterationContinuum
import Continuum.AdjustmentCovers
import Continuum.OrdinalPreserved
import Continuum.FlexibleCut

/-!
# Boolean interpretation of H(ω₂) after a collapse

The forcing can collapse many ground cardinals. Its chain condition
is used at θ only. Objects of hereditary size at most ω₁ in the
extension are selected inside an ambient family of θ-sized names.
-/
namespace Moore.PsiBool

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

variable {P : Type} [Preorder P] {θ τ κ : Cardinal.{0}} {p : P}

theorem hits (s : SecondUncountable P θ) {I : Type} (inf : ℵ₀ ≤ κ) (lt : κ < θ)
    (size : #I ≤ κ) : Nonempty (Hits P ℵ₁ I) := by
  have pos : 0 < κ.ord := lt_ord.mpr (by simpa using aleph0_pos.trans_le inf)
  obtain ⟨f,h⟩ := s.collapse _ pos (ord_lt_ord.mpr lt)
  obtain ⟨e⟩ : Nonempty (I ↪ Index κ) :=
    (Cardinal.le_def _ _).mp (size.trans_eq (mk_ord_toType _).symm)
  exact ⟨⟨fun i x => f i (e x),
    fun i x y q a b => e.injective ((h q).2.1 i _ _ a b),
    fun x q => (some_at ..).mp ((h q).2.2 (e x)) q le_rfl⟩⟩

variable [Nonempty P]

def inside (x : Obj P) := small x (ground P (ℵ₁ : Cardinal.{0}).ord)

theorem inside_of_packed (s : SecondUncountable P θ) (inf : ℵ₀ ≤ κ)
    (lt : κ < θ) {x : Obj P} (g : Packed κ x) (q : P) : (inside x).atCond q := by
  obtain ⟨I,size,f,cl,i,rfl⟩ := g
  obtain ⟨h⟩ := hits s inf lt size
  refine (Internal.small_iff ..).mpr ?_
  intro r _
  exact ⟨r,le_rfl,_,_,family_entry f i r,closed_transitive f cl r,h.covers f r⟩

theorem inside_congr {x y : Obj P} (e : (x =ᴮ y).atCond p) (m : (inside x).atCond p) :
    (inside y).atCond p := by
  apply (Internal.small_iff ..).mpr
  intro r l
  obtain ⟨q,k,z,f,a,t,c⟩ := (Internal.small_iff ..).mp m r l
  exact ⟨q,k,z,f,mem_subst (Value.down _ (k.trans l) e) (eq_refl _ _) a,t,c⟩

theorem first (s : SecondUncountable P θ) (x : Obj P) :
    ordinalValue x ⊓ small x (ground P (ℵ₀ : Cardinal.{0}).ord) =
      x ∈ᴮ ground P (ℵ₁ : Cardinal.{0}).ord := by
  have e : Order.succ (ℵ₀ : Cardinal.{0}) = ℵ₁ := by rw [← aleph_zero,succ_aleph,zero_add]
  rw [← e]
  exact successor_preserved le_rfl (by rw [e]; exact s.first) _

theorem second (s : SecondUncountable P θ) (x : Obj P) :
    ordinalValue x ⊓ inside x = x ∈ᴮ ground P θ.ord := by
  refine successor_from_covers s.larger s.second ?_ x
  intro a ha q
  have below := (isSuccLimit_ord (aleph0_lt_aleph_one.trans s.larger).le).succ_lt ha
  obtain ⟨f,h⟩ := s.collapse _ (zero_le.trans_lt (Order.lt_succ _)) below
  let H : Hits P ℵ₁ (Order.succ a).ToType :=
    ⟨f,fun i u v p => (h p).2.1 i u v,fun u p => (some_at ..).mp ((h p).2.2 u) p le_rfl⟩
  exact H.cover _ q

theorem levels (s : SecondUncountable P θ) {n : ℕ} (v : Translate.Env P n) (i : Fin n) :
    evalF v (level 2 i) = Internal.get v i =ᴮ ground P θ.ord := by
  rw [level]
  have mu (y : Obj P) :
      evalF (P := P) (DVec.cons y v) (level 1 0) =
        y =ᴮ ground P (ℵ₁ : Cardinal.{0}).ord := by
    rw [level,select (DVec.cons y v) (ground P (ℵ₀ : Cardinal.{0}).ord) (level 0 0) _ (fun y => zero_value y)]
    exact nextF_of (first s) _ _ _ rfl
  rw [select _ _ _ _ mu]
  exact nextF_of (second s) _ _ _ rfl

theorem mu_level (s : SecondUncountable P θ) {n : ℕ} (v : Translate.Env P n) (i : Fin n) :
    evalF v (level 1 i) = Internal.get v i =ᴮ ground P ω₁ := by
  rw [level,select v (ground P (ℵ₀ : Cardinal.{0}).ord) (level 0 0) _ (fun y => zero_value y)]
  rw [← ord_aleph]
  exact nextF_of (first s) _ _ _ rfl

def name (θ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P]
    (t : Continuum.SmallName.Tree θ P) : Obj P := t.name.interpretation

def box (θ : Cardinal.{0}) (P : Type) [Preorder P] [Nonempty P] : Obj P :=
  bSet.mk _ (name θ P) (inside ∘ name θ P)

theorem ambient (o : Outcome P θ τ) (x : Obj P) :
    inside x ≤ x ∈ᴮ domain θ P := by
  have inf := (aleph0_lt_aleph_one.trans o.second.larger).le
  rw [← small_eq inf o.chain.collects]
  exact Continuum.FiniteHeight.Template.Boolean.small_mono o.second.larger.le

theorem box_eq (o : Outcome P θ τ) (x : Obj P) :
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

theorem omega_eq (o : Outcome P θ τ) {α : Type} (v : α → Obj P) (a : α)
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

variable {α X U E : Type} {n : ℕ}

def members (d : Obj P) (x : X → Obj P) := ⨅ i, x i ∈ᴮ d

/-- Exact finite-block evaluation for an arbitrary Boolean set. -/
theorem vec (v : α → Obj P) (b : α) (f : Matrix (α ⊕ Fin n)) :
    truth (Matrix.vec b f) v =
      ⨆ x : Fin n → Obj P, members (v b) x ⊓ truth f (Sum.elim v x) := by
  induction n generalizing α with
  | zero =>
    have e (x : Fin 0 → Obj P) :
        v ∘ Sum.elim id Fin.elim0 = Sum.elim v x := by
      funext i
      rcases i with _|i
      · rfl
      · exact Fin.elim0 i
    rw [Matrix.vec,truth_rename]
    exact le_antisymm
      (le_iSup_of_le Fin.elim0 (by rw [e Fin.elim0]; simp [members]))
      (iSup_le fun x => by rw [e x]; exact inf_le_right)
  | succ n ih =>
    have e (a : Obj P) (x : Fin n → Obj P) :
        Sum.elim (Matrix.add v a) x ∘ Matrix.shiftVec = Sum.elim v (Fin.cons a x) := by
      funext i
      rcases i with _|i
      · rfl
      · cases i using Fin.cases <;> rfl
    rw [Matrix.vec,truth_exists]
    simp only [ih,Matrix.add_some,truth_rename,e]
    apply Value.ext
    intro p
    rw [some_at,some_at]
    constructor
    · intro h q l
      obtain ⟨r,k,a,m,g⟩ := h q l
      obtain ⟨s,d,x,z,t⟩ := (some_at ..).mp g r le_rfl
      refine ⟨s,d.trans k,Fin.cons a x,(all_at ..).mpr ?_,t⟩
      intro i
      cases i using Fin.cases with
      | zero => exact Value.down _ d m
      | succ i => exact (all_at ..).mp z i
    · intro h q l
      obtain ⟨r,k,x,m,t⟩ := h q l
      have w := (all_at ..).mp m
      refine ⟨r,k,x 0,w 0,(some_at ..).mpr ?_⟩
      intro s d
      refine ⟨s,le_rfl,Fin.tail x,(all_at ..).mpr (fun i => Value.down _ d (w i.succ)),?_⟩
      rw [Fin.cons_self_tail]
      exact Value.down _ d t

theorem block (v : α → Obj P) (e : X ≃ Fin n) (b : α) (f : Matrix (α ⊕ X)) :
    truth (Matrix.block e b f) v =
      ⨆ x : X → Obj P, members (v b) x ⊓ truth f (Sum.elim v x) := by
  have h (y : Fin n → Obj P) :
      Sum.elim v y ∘ Sum.map id e = Sum.elim v (y ∘ e) := by
    funext i
    cases i <;> rfl
  have m (y : Fin n → Obj P) : members (v b) y = members (v b) (y ∘ e) :=
    (e.surjective.iInf_comp (fun i => y i ∈ᴮ v b)).symm
  rw [Matrix.block,vec]
  simp only [truth_rename,h]
  refine le_antisymm (iSup_le fun y => le_iSup_of_le (y ∘ e) (by rw [m y])) ?_
  apply iSup_le
  intro x
  apply le_iSup_of_le (x ∘ e.symm)
  rw [m (x ∘ e.symm)]
  simp [Function.comp_assoc]

variable [Fintype U] [Fintype E]

def admitted (x : X → Obj P) : Value P := ⨅ i, inside (x i)

def sentence (P : Type) [Preorder P] [Nonempty P] (s : Syntax.Sentence U E) : Value P :=
  ⨅ u : Option U → Obj P, (admitted u)ᶜ ⊔
    ⨆ e : E → Obj P, admitted e ⊓ truth s.matrix (env u e)

theorem relative_eq (o : Outcome P θ τ) (s : Syntax.Sentence U E)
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

theorem closed_eq (o : Outcome P θ τ) (s : Syntax.Sentence U E) :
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

open Continuum.SmallName.Internal (atMost)
open Continuum.Value (le_cone)
open Moore.PhiTree.Boolean (continuumEq)

theorem continuum (o : Outcome P θ τ) : continuumEq P τ = ⊤ := by
  obtain ⟨F,g⟩ := o.lower
  let A := Coordinates.ord P (ℵ₀ : Cardinal.{0}).ord
  let b (i : Index τ) := A.write (F i)
  simp only [continuumEq,compare_upper o.upper,top_inf_eq]
  rw [ground_eq]
  apply compare_lower _ _ b
  · intro i p
    rw [ground_eq]
    exact A.power _ _
  · intro i j p eq
    by_contra ne
    obtain ⟨q,l,n,a,b'⟩ := g p i j ne
    rw [← congrFun (A.trace_write (F i)) n] at a
    rw [← congrFun (A.trace_write (F j)) n] at b'
    exact b' _ le_rfl (mem_subst (eq_refl _ _) (Value.down _ l eq) a)

theorem large (o : Outcome P θ τ) (lt : θ < τ) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (atMost 2) = ⊥ := by
  unfold atMost
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P θ.ord) _ _ (fun y => levels o.second (DVec.cons y DVec.nil) 0)]
  rw [select _ (bSet.bv_powerset bSet.omega) _ _ (fun _ => rfl)]
  rw [injects_eq]
  obtain ⟨F,g⟩ := o.lower
  let A := Coordinates.ord P (ℵ₀ : Cardinal.{0}).ord
  let b (i : Index τ) := A.write (F i)
  have mem (i) (p : P) : (b i ∈ᴮ bSet.bv_powerset bSet.omega).atCond p := by
    have m : (b i ∈ᴮ bSet.bv_powerset (ground P (ℵ₀ : Cardinal.{0}).ord)).atCond p := by
      rw [ground_eq]
      exact A.power _ _
    exact mem_subst (eq_refl _ _) (le_cone.mp (bSet.bv_powerset_congr
      (le_cone.mpr (eq_flip (omega_is_ground p))))) m
  apply bot_unique
  intro p h
  obtain ⟨r,_,f,c⟩ := (some_at ..).mp h p le_rfl
  have cover : CoveredAt θ (bSet.bv_powerset bSet.omega) f r := (cover_iff ..).mp c
  let Y (i : Index θ) (j : Index τ) := bSet.pair (b j) (slot P i) ∈ᴮ f
  refine no_partial (p := r) (o.preserves τ lt.le) lt Y ?_
    (fun j => (some_at ..).mpr (cover.1 _ _ le_rfl (mem j r)))
  intro q l u i j a d
  have eq := cover.2 _ _ _ _ l (mem i q) (mem j q) a d
  by_contra ne
  obtain ⟨t,k,n,x,y⟩ := g q i j ne
  rw [← congrFun (A.trace_write (F i)) n] at x
  rw [← congrFun (A.trace_write (F j)) n] at y
  exact y _ le_rfl (mem_subst (eq_refl _ _) (Value.down _ k eq) x)

end
end Moore.PsiBool
