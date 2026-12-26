import Moore.Recipe

/-!
Ground nodes as actual countable projections. No elementarity is used
to translate the cut inequalities into the oscillation hypotheses.
-/
namespace Moore.Coding
open Traces Set Cardinal Ordinal Reading Iteration
open Iteration.Skolem (AtCut Node Geometry)
open Reading.Check (index index_val)
noncomputable section
universe u

def Targets (K : Key) (t : O → Word) : Prop :=
  ∀ δ < ω₁, Order.IsSuccLimit δ → ∃ f, Check.Presentation (index δ) (t δ) K f

theorem targets (K : Key) : ∃ t, Targets K t := by
  classical
  obtain ⟨C,hc⟩ := ladder_exists
  have next (δ : O) : ∃ w, δ < ω₁ → Order.IsSuccLimit δ →
      ∃ f, Check.Presentation (index δ) w K f := by
    by_cases h : δ < ω₁ ∧ Order.IsSuccLimit δ
    · have a : LadderAt C (index δ).toOrd.val := by rw [index_val h.1]; exact hc _ h.1 h.2
      obtain ⟨w,e,p⟩ := Check.presentation_exists a K
      exact ⟨w,fun _ _ => ⟨e,p⟩⟩
    exact ⟨fun _ => false,fun l s => (h ⟨l,s⟩).elim⟩
  exact Classical.axiomOfChoice next

namespace Data
variable {θ τ : Cardinal.{0}} {A : Type u} {T : Template}
  (M : Data A T θ τ) {i : O} {x y : Set A}

def aligned (G : Geometry M.order) (i : O) :=
  (M.cuts i).a = (G.cut (Order.succ i) 0).ord ∧
  (M.cuts i).b = (G.cut (Order.succ i) 1).ord ∧
  (M.cuts i).c = (G.cut (Order.succ i) 2).ord ∧
  ω₁ < (M.cuts i).a ∧ (M.cuts i).a < (M.cuts i).b ∧ (M.cuts i).b < (M.cuts i).c

theorem node_count (i : O) (h : y.Countable) : (M.node i y).Countable :=
  h.preimage (M.frame.ord_inj.comp (Subtype.val_injective.comp ToType.mk.symm.injective))

theorem node_init (i : O) {δ : O} (lt : δ < ω₁)
    (init : ∀ a < ω₁, M.frame.obj a ∈ y ↔ a < δ) :
    otp (M.node i y) ω₁ = δ ∧ InitialMu (M.node i y) := by
  have eq : otp (M.node i y) ω₁ = δ := by
    refine Eq.trans ?_ (type_toType δ)
    apply type_eq.mpr
    let f : proj (M.node i y) ω₁ → δ.ToType := fun v =>
      ToType.mk ⟨v.val.toOrd.val,(init _ v.property.2).mp v.property.1⟩
    have inc : StrictMono f := fun _ _ m => ToType.mk.strictMono
      (ToType.mk.symm.strictMono m)
    have onto : Function.Surjective f := by
      intro z
      let v : (M.cuts i).c.ToType :=
        ToType.mk ⟨z.toOrd.val,(z.toOrd.property.trans lt).trans (M.cuts i).hc⟩
      have e : v.toOrd.val = z.toOrd.val := by simp [v,ToType.toOrd]
      have lo := e.trans_lt z.toOrd.property
      refine ⟨⟨v,(init _ (lo.trans lt)).mpr lo,lo.trans lt⟩,ToType.mk.symm.injective ?_⟩
      exact Subtype.ext (by simp [f,ToType.toOrd,v])
    exact ⟨⟨Equiv.ofBijective f ⟨inc.injective,onto⟩,inc.lt_iff_lt⟩⟩
  exact ⟨eq,eq.trans_lt lt,fun v hv => eq.symm ▸ init v.toOrd.val hv⟩

theorem elem {d : O} (hle : d ≤ (M.cuts i).c) (hd : ∀ a < d, M.frame.obj a ∈ y →
    ∃ b < d, M.frame.obj b ∈ y ∧ a < b)
    (zero : M.frame.obj 0 ∈ y) (pos : 0 < d) :
    Order.IsSuccLimit (otp (M.node i y) d) := by
  have add {b} (hb : b < d) (m : M.frame.obj b ∈ y) :
      ∃ z ∈ proj (M.node i y) d, z.toOrd.val = b := by
    refine ⟨ToType.mk ⟨b,hb.trans_le hle⟩,?_,?_⟩
    · simp [proj,node,ToType.toOrd,m,hb]
    · simp [ToType.toOrd]
  obtain ⟨z,hz,_⟩ := add pos zero
  rw [Order.isSuccLimit_iff_of_orderBot,otp,isSuccPrelimit_type_lt_iff]
  refine ⟨type_ne_zero_iff_nonempty.mpr ⟨⟨z,hz⟩⟩,⟨?_⟩⟩
  intro w
  obtain ⟨b,hb,mb,lt⟩ := hd _ w.property.2 w.property.1
  obtain ⟨v,hv,e⟩ := add hb mb
  exact ⟨⟨v,hv⟩,ToType.mk.symm.lt_iff_lt.mp (lt.trans_eq e.symm)⟩

variable {M} {G : Geometry M.order}
abbrev OnLevel (G : Geometry M.order) (i : O) (x : Set A) :=
  Node M.frame G.cut (Order.succ i) x

namespace OnLevel

theorem starts (h : OnLevel G i y) :
    otp (M.node i y) ω₁ = M.frame.height y ∧ InitialMu (M.node i y) :=
  M.node_init i (h.count.trans_eq (ord_aleph 1))
    (fun _ ha => h.initial _ (ha.trans_eq (ord_aleph 1).symm))

theorem ladder (h : OnLevel G i y) {C : LadderTable} (good : GoodLadder C) :
    LadderAt C (otp (M.node i y) ω₁) :=
  good _ h.starts.2.1 (h.starts.1.symm ▸ h.limit)

theorem presents (h : OnLevel G i y) (t : Targets T.key M.target)
    (C : LadderTable) :
    Presents (oscillation C (M.cuts i).a (M.cuts i).b (M.cuts i).c (M.cuts i).hc)
      (M.node i y) (M.target (M.frame.height y)) T.key := by
  have ok := Check.chart_ok (M.cuts i).a (M.cuts i).b (M.node_count i h.small) h.starts.2
  apply (Check.present_iff ok).mp
  simp only [Check.chart,h.starts.1]
  exact t _ (h.count.trans_eq (ord_aleph 1)) h.limit

theorem row (h : OnLevel G i y) {C : LadderTable} (good : GoodLadder C)
    (j : Fin 3) {d : O} (e : d = (G.cut (Order.succ i) j).ord)
    (le : d ≤ (M.cuts i).c) :
    LadderAt C (otp (M.node i y) d) := by
  subst d
  obtain ⟨_,hz,above⟩ := (h.atSucc i rfl).2 j
  exact good _ (count_cut (M.node_count i h.small) _)
    (M.elem le above hz (lt_ord.mpr (by simpa using aleph0_pos.trans (G.large _ _))))

theorem bound (hx : OnLevel G i x) (hy : OnLevel G i y)
    (l : M.frame.Below (Order.succ i) x y)
    (j : Fin 3) {d : O} (e : d = (G.cut (Order.succ i) j).ord)
    (le : d ≤ (M.cuts i).c) : CutBound (M.node i x) (M.node i y) d := by
  subst d
  have lt : M.order.bound (Order.succ i) j x < M.order.bound (Order.succ i) j y := l.2.2.2 j
  rw [G.bound _ _ _ hx.small,G.bound _ _ _ hy.small] at lt
  obtain ⟨b,hb,mb,lx⟩ := Skolem.lt_rank.mp lt
  let v : (M.cuts i).c.ToType := ToType.mk ⟨b,hb.trans_le le⟩
  have eq : v.toOrd.val = b := by simp [v,ToType.toOrd]
  refine ⟨v,⟨show M.frame.obj v.toOrd.val ∈ y by rwa [eq],eq.trans_lt hb⟩,?_⟩
  intro z hz
  rw [eq]
  exact lt_of_lt_of_le (Skolem.lt_rank.mpr ⟨_,hz.2,hz.1,le_rfl⟩) lx

theorem pair (hx : OnLevel G i x) (hy : OnLevel G i y)
    (l : M.frame.Below (Order.succ i) x y) (ok : M.aligned G i)
    {C : LadderTable} (good : GoodLadder C) :
    PairOK C (M.cuts i).a (M.cuts i).b (M.node i x) (M.node i y) := by
  obtain ⟨a,b,c,_,ab,bc⟩ := ok
  have ac := (ab.trans bc).le
  exact ⟨hx.starts.2,hy.starts.2,hx.starts.1.trans_lt (l.1.trans_eq hy.starts.1.symm),
    hy.ladder good,hx.bound hy l 0 a ac,hx.bound hy l 1 b bc.le,hx.bound hy l 2 c le_rfl,
    hy.row good 0 a ac,hy.row good 1 b bc.le,hy.row good 2 c le_rfl⟩

end OnLevel

end Data
end
end Moore.Coding
