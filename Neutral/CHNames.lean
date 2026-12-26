import Neutral.CHEffects
/-! Code all names needed for a fixed Π₂ claim by trees of width ω₁.
This treats the ALM input uniformly without modifying its matrix. -/
namespace Neutral.CH
open Moore Continuum SmallName Internal Cardinal Ordinal
open scoped Flypitch bSet Classical
noncomputable section
variable {P R : Type} [Preorder P] [Preorder R]

theorem thin (cc : ChainCondition two P) : AntichainBound ℵ₁ P := by
  intro t a
  rw [← Order.lt_succ_iff,succ]
  by_contra! b
  obtain ⟨i,j,n,h⟩ := cc.many (fun i : t => i.val) b
  exact a i.property j.property (fun e => n (Subtype.ext e)) h

abbrev Name (P : Type) := SmallName ℵ₁ P
abbrev TreeName (P : Type) := SmallName.Tree ℵ₁ P
abbrev Req (b : Logic.Claim) (P : Type) := Option b.U → TreeName P

def ordName (p : P) (β : Ordinal.{0}) (h : β ≤ ω₁) : Name P :=
  .node β.ToType ((mk_toType β).le.trans ((Ordinal.card_le_card h).trans_eq (card_omega 1)))
    (fun _ => p) (fun i => ordName p i.toOrd.val (i.toOrd.property.le.trans h))
termination_by β
decreasing_by exact i.toOrd.property

omit [Preorder P] [Preorder R] in
theorem ord_map (g : P → R) (p : P) (β : Ordinal.{0}) (h : β ≤ ω₁) :
    SmallName.map g (ordName p β h) = ordName (g p) β h := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ordName,SmallName.map,ordName]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

theorem ord_eq [Nonempty P] {p : P} (u : ∀ q, q ≤ p) (β : Ordinal.{0}) (h : β ≤ ω₁) :
    (ordName p β h).interpretation = ground P β := by
  have e : Value.cone p = ⊤ := top_unique fun _ _ q _ => ⟨q,le_rfl,u _⟩
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rw [ordName,interpretation,ground_eq,family,e]
    congr 1
    exact funext fun i => ih _ i.toOrd.property _

def layout (b : Logic.Claim) (p : P) (u : Option b.U → Name P) (v : b.E → Name P) :
    Unit ⊕ Option b.U ⊕ b.E → Name P :=
  Sum.elim (fun _ => ordName p ω₁ le_rfl) (Sum.elim u v)

def Answer (b : Logic.Claim) (p : P) (u : Option b.U → Name P) :=
  ∀ q : P, ∃ r ≤ q, ∃ v, SmallName.check b.sentence.matrix (layout b p u v) r

variable {b : Logic.Claim}

theorem carry (π : Extension P R) (p : P) (u : Option b.U → Name P) (a : Answer b p u) :
    Answer b (π.send p) (SmallName.map π.send ∘ u) := by
  intro r
  obtain ⟨q,l,v,m⟩ := a (π.proj r)
  obtain ⟨s,k,g⟩ := π.lift r q l
  refine ⟨s,k,SmallName.map π.send ∘ v,?_⟩
  have eq : layout b (π.send p) (SmallName.map π.send ∘ u) (SmallName.map π.send ∘ v) =
      SmallName.map π.send ∘ layout b p u v := by
    funext i
    rcases i with _|(_|_)
    · exact (ord_map ..).symm
    · rfl
    · rfl
  rw [eq,π.check_iff,g]
  exact m

variable [Nonempty P]

theorem inside_iff (cc : ChainCondition two P) (x : Obj P) :
    PsiBool.inside x = x ∈ᴮ domain ℵ₁ P :=
  small_eq aleph0_lt_aleph_one.le (thin cc).collects _

theorem named_inside (cc : ChainCondition two P) (x : Name P) (p : P) :
    (PsiBool.inside x.interpretation).atCond p := by
  rw [inside_iff cc,domain,family_mem]
  obtain ⟨t,e⟩ := represent x
  exact fun q _ => ⟨q,le_rfl,t,(same_value ..).mpr (e q)⟩

theorem claim (o : CHDom.Frame P two)
    (works : ∀ x : Req b P, ∃ p, (∀ q, q ≤ p) ∧ Answer b p (SmallName.Tree.name ∘ x)) :
    Boolean.Forces P b := by
  apply (CHDom.force_iff o).mpr
  intro u q m
  have e : ∀ i, (u i ∈ᴮ domain ℵ₁ P).atCond q := by
    intro i
    rw [← inside_iff o.chain]
    exact m i
  obtain ⟨r,k,x,v⟩ := PhiTree.Boolean.local_tuple (fun t : TreeName P => t.name.interpretation) u e
  obtain ⟨p,g,a⟩ := works x
  obtain ⟨s,l,w,d⟩ := a r
  refine ⟨s,l.trans k,interpretation ∘ w,fun _ => named_inside o.chain _ _,?_⟩
  apply truth_subst _ ((check_value ..).mpr d)
  rintro (_|(_|i))
  · change ((ordName p ω₁ le_rfl).interpretation =ᴮ ground P ω₁).atCond s
    rw [ord_eq g]
    exact eq_refl _ _
  · exact eq_flip (Value.down _ l (v _))
  · exact eq_refl _ _
end
end Neutral.CH
