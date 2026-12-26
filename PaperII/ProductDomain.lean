import PaperII.PositionIndex
import PaperII.Fixed
import Continuum.RelativeRoom
import Continuum.AdjustmentProduct

/-! # Adding a closed factor to the high-target forcing

The high-target order R may be arbitrarily large. The closed factor
Y can reduce an alleged antichain to one ground family of R-conditions.
We then use the resulting relative chain condition to collect a strictly
small family of names on a common cone.
-/
namespace PaperII.Product
open Cardinal Continuum Preparation Set Value
noncomputable section
variable {θ : Cardinal.{0}} {Y R : Type} [Preorder Y] [Preorder R]

theorem quotient (reg : RegularHeight θ) (cl : ShortClosed (Order.succ θ) Y)
    (cc : ChainCondition θ R) : (Projection.left Y R).QuotientCC θ := by
  intro p X active bad
  let D (i : Index θ) (q : Y) := (∃ x, (X i x).atCond q ∧ q ≤ x.1) ∨
    (∀ r ≤ q, ∀ x, ¬ (X i x).atCond r)
  have dense (i q) (l : q ≤ p) : ∃ r ≤ q, D i r := by
    by_cases ok : ∃ r ≤ q, ∃ x, (X i x).atCond r
    · obtain ⟨r,u,x,t⟩ := ok
      obtain ⟨s,a,b⟩ := active r (u.trans l) i x t r le_rfl
      exact ⟨s,a.trans u,.inl ⟨x,Value.down _ a t,b⟩⟩
    exact ⟨q,le_rfl,.inr fun r h x a => ok ⟨r,h,x,a⟩⟩
  have down (i q r) (l : r ≤ q) : D i q → D i r := by
    rintro (⟨x,m,a⟩|n)
    · exact .inl ⟨x,Value.down _ l m,l.trans a⟩
    exact .inr fun s k => n s (k.trans l)
  obtain ⟨q,l,h⟩ := Batch.together (Neutral.Adjust.height reg.unct.le) cl
    ((mk_ord_toType θ).trans_lt (Order.lt_succ _)) p D dense down
  let S := {i | ∃ x, (X i x).atCond q ∧ q ≤ x.1}
  choose x hx le using fun i : S => i.property
  have sm : #S < θ := by
    by_contra! big
    obtain ⟨i,j,n,z,a,b⟩ := cc.many (fun i : S => (x i).2) big
    exact bad _ l _ _ (fun e => n (Subtype.ext e)) _ _ (hx i) (hx j)
      (q,z) ⟨le i,a⟩ ⟨le j,b⟩ (le_cone.mp le_rfl)
  obtain ⟨a,w⟩ := reg.strict_bound sm Subtype.val
  exact ⟨q,l,a,fun r k i x t => w ⟨i,(h i).resolve_right (fun u => u r k x t)⟩⟩

def ShortSelection (θ : Cardinal.{0}) (P : Type) [Preorder P] : Prop :=
  ∀ {I : Type}, #I < θ → ∀ (s : I → Set P) (p : P),
    ∃ q ≤ p, ∃ t : I → Set P, (∀ i, t i ⊆ s i) ∧ #(Σ i, ↥(t i)) < θ ∧
      ∀ i r, r ≤ q → r ∈ s i → ∃ u ∈ t i, Compatible r u

theorem collect (reg : RegularHeight θ) (cl : ShortClosed (Order.succ θ) Y)
    (cc : ChainCondition θ R) : ShortSelection θ (Y × R) := by
  intro I size s p
  let π := Projection.left Y R
  have c : ShortClosed θ Y := Batch.shorter (Order.lt_succ _).le cl
  have u := quotient reg cl cc
  choose T sub anti pred using fun i => antichain (s i)
  let D (i : I) (q : Y) := ∃ A : Set (T i), #A < θ ∧
    ∀ x : T i, Compatible q (π.proj x.val) → x ∈ A
  obtain ⟨q,l,h⟩ := Batch.together reg c size p.1 D
    (fun i t _ => restrict_anti reg c u (anti i) t) (by
      rintro i a b k ⟨v,z,g⟩
      exact ⟨v,z,fun x ⟨w,m,n⟩ => g x ⟨w,m.trans k,n⟩⟩)
  choose A small ok using h
  refine ⟨(q,p.2),⟨l,le_rfl⟩,fun i => Subtype.val '' A i,?_,?_,?_⟩
  · rintro i _ ⟨x,_,rfl⟩
    exact sub i x.property
  · rw [mk_sigma]
    exact sum_lt_of_isRegular reg.reg size fun i => mk_image_le.trans_lt (small i)
  intro i r d m
  obtain ⟨a,b,t,v,w⟩ := pred i r m
  exact ⟨a,⟨⟨a,b⟩,ok i _ ⟨t.1,v.1.trans d.1,w.1⟩,rfl⟩,t,v,w⟩

/- Generalize Neutral.Long.compress using only the selection principle
for the ordinal labels. This is needed when the product itself has a
large antichain in its closed factor. -/
open Neutral.Long SmallName SmallName.Internal
open scoped Flypitch bSet Classical
variable {P : Type} [Preorder P] [Nonempty P] {p : P}
open bSet
theorem compress (big : ℵ₁ < θ) (chooseSmall : ShortSelection θ P)
    (x : Obj P) {z f : Obj P} (tr : TransitiveAt z p)
    (bound : CoveredAt ℵ₁ z f p) (q : P) (qp : q ≤ p) (mem : (x ∈ᴮ z).atCond q) :
    ∃ r ≤ q, ∃ y : SmallName θ P, Narrow y ∧ (x =ᴮ y.interpretation).atCond r := by
  induction x generalizing q with
  | mk I a b ih =>
    let x : Obj P := .mk I a b
    have entry (i : I) (r) (rq : r ≤ q) (h : (b i).atCond r) : (a i ∈ᴮ z).atCond r :=
      tr x _ r (rq.trans qp) ((x ∈ᴮ z).down rq mem) (entry_mem x i h)
    let S (l : Index ℵ₁) := {r : P | r ≤ q ∧ ∃ i, (b i).atCond r ∧
      (bSet.pair (a i) (slot P l) ∈ᴮ f).atCond r ∧
      ∃ y : SmallName θ P, Narrow y ∧ (a i =ᴮ y.interpretation).atCond r}
    obtain ⟨r,rq,t,sub,size,hit⟩ := chooseSmall ((mk_ord_toType _).le.trans_lt big) S q
    let B := Σ l, ↥(t l)
    let d := fun j : B => j.2.val
    have ok (j : B) : d j ∈ S j.1 := sub _ j.2.property
    choose i on lab y ny ey using fun j : B => (ok j).2
    refine ⟨r,rq,.node B size.le d y,⟨size,ny⟩,?_⟩
    rw [interpretation,bSet.bv_eq,inf_at,all_at,all_at]
    constructor
    · intro k
      apply (imp_at ..).mpr
      intro u ur bk
      apply (exists_at d (fun j => (a k =ᴮ (y j).interpretation)) u).mpr
      intro s su
      have uq := ur.trans rq
      obtain ⟨v,vs,l,g⟩ := bound.1 _ u (uq.trans qp) (entry k _ uq bk) s su
      have vq := vs.trans (su.trans uq)
      obtain ⟨o,ov,w,lw,e⟩ := ih k v (vq.trans qp) (entry k _ vq ((b k).down (vs.trans su) bk))
      have ou := ov.trans (vs.trans su)
      obtain ⟨t,ht,c,co,ct⟩ := hit l o (ou.trans ur)
        ⟨ov.trans vq,k,(b k).down ou bk,Value.down _ ov g,w,lw,e⟩
      let j : B := ⟨l,t,ht⟩
      have cq := co.trans (ou.trans uq)
      have h := bound.2 (a k) (a (i j)) l c (cq.trans qp)
        (entry k _ cq ((b k).down (co.trans ou) bk))
        (entry _ _ cq ((b (i j)).down ct (on j)))
        (Value.down _ (co.trans ov) g) (Value.down _ ct (lab j))
      exact ⟨c,co.trans (ov.trans vs),j,ct,eq_trans h (Value.down _ ct (ey j))⟩
    · intro j
      apply (joint_at ..).mpr
      intro t _ td
      rw [some_at]
      exact fun s st => ⟨s,le_rfl,i j,(b (i j)).down (st.trans td) (on j),
        Value.down _ (st.trans td) (ey j)⟩

open Moore.PsiBool

theorem compress_inside (big : ℵ₁ < θ) (cap : ShortSelection θ P)
    {x : Obj P} (m : (inside x).atCond p) :
    ∃ r ≤ p, ∃ t : SmallName θ P, Narrow t ∧ (x =ᴮ t.interpretation).atCond r := by
  obtain ⟨q,l,z,f,g,a,b⟩ := (small_iff x ℵ₁ p).mp m p le_rfl
  obtain ⟨r,k,t,w,e⟩ := compress big cap x a b _ le_rfl g
  exact ⟨r,k.trans l,t,w,e⟩

/-- The product only needs strict selection at θ to identify the
domain of the translated sentence. -/
theorem box_eq (big : ℵ₁ < θ) (cap : ShortSelection θ P) (x : Obj P) :
    inside x = x ∈ᴮ Moore.PsiBool.box θ P := by
  apply Value.ext
  intro p
  rw [raw_member]
  constructor
  · intro m q l
    obtain ⟨r,k,t,n,e⟩ := compress_inside big cap ((inside x).down l m)
    obtain ⟨w,_,u⟩ := form t n
    have v := eq_trans e ((same_value ..).mpr (u r))
    exact ⟨r,k,w,inside_congr v ((inside x).down (k.trans l) m),v⟩
  · intro h
    apply Value.regular
    intro q l
    obtain ⟨r,k,t,m,e⟩ := h q l
    exact ⟨r,k,inside_congr (eq_flip e) m⟩

open Moore Ordinal
open Moore.PhiTree.Boolean (closed relative env layout)
open Moore.Iteration (SecondUncountable)
open Neutral
variable {U E : Type} [Fintype U] [Fintype E]

theorem relative_eq (big : ℵ₁ < θ) (cap : ShortSelection θ P) (s : Syntax.Sentence U E)
    (v : Fin 2 → Obj P) (d : v 0 = box θ P) (m : v 1 = SmallName.ground P ω₁) :
    truth (relative s) v = sentence P s := by
  have mem {Y : Type} (x : Y → Obj P) : members (v 0) x = admitted x := by
    simp only [members,admitted,d,box_eq big cap]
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

theorem closed_eq (s₂ : SecondUncountable P θ) (cap : ShortSelection θ P) (s : Syntax.Sentence U E) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed s) = sentence P s := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (SmallName.ground P ω₁) _ _ (fun y => mu_level s₂ (DVec.cons y DVec.nil) 0)]
  have size (x : Obj P) : small x (SmallName.ground P ω₁) = x ∈ᴮ box θ P := by
    rw [← box_eq s₂.larger cap,inside,ord_aleph]
  rw [select _ _ _ _ (domain_by _ _ size)]
  unfold evalF
  rw [Translate.encode_eq]
  exact relative_eq s₂.larger cap s _ rfl rfl


theorem force_iff (s₂ : SecondUncountable P θ) (cap : ShortSelection θ P) {a : Logic.Claim} :
    Boolean.Forces P a ↔ Boolean.Positive (P := P) inside a := by
  rw [Boolean.Forces,closed_eq s₂ cap,Boolean.iff_top]

end
end PaperII.Product
