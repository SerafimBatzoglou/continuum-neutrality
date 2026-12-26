import Moore.PhiInput
import Moore.First
import Continuum.OmegaTruth
import Continuum.HereditaryDomain
import Continuum.LocalCollection
import Continuum.SetPower

/-!
# Boolean truth of the literal first sentence

The order and height graphs can be arbitrary Boolean relations. Their
truth value for validity gates the input to the specializing iteration.
The two output graphs are names for the list and the color assignment.
We then interpret the compiled bounded membership formula on arbitrary
Boolean sets, restricting its two outer blocks to hereditary size < ℵ₂.
-/

namespace Moore.PhiTree.Boolean

open Moore.Branches Moore.FS
open Moore.Syntax (Q number finite_val firstLimit)
open Cardinal
open Continuum (Value CCC Index)
open Continuum.Value (all_at some_at inf_at imp_at)

noncomputable section
variable {P : Type} [Preorder P]

abbrev Graph (P : Type) [Preorder P] := Level → Level → Value P

def eval {S : Type} (g : S → Graph P) (v : ℕ → Level) : Q S → Value P
  | .rel a i j => g a (v i) (v j)
  | .eq i j => Value.const P (v i = v j)
  | .lt i j => Value.const P (v i < v j)
  | .fin i => Value.const P (v i < firstLimit)
  | .neg t => (eval g v t)ᶜ
  | .and t u => eval g v t ⊓ eval g v u
  | .or t u => eval g v t ⊔ eval g v u
  | .imp t u => (eval g v t)ᶜ ⊔ eval g v u
  | .all i t => ⨅ x, eval g (Function.update v i x) t
  | .ex i t => ⨆ x, eval g (Function.update v i x) t

/-- The validity and output checks are Boolean counterparts of
`Syntax.Chart.Valid` and `Syntax.Chart.Output`. -/
def valid (R H : Graph P) : Value P :=
  (⨅ x, ⨅ y, (R x y)ᶜ ⊔ (R x x ⊓ R y y)) ⊓
  ((⨅ x, (R x x)ᶜ ⊔ (⨆ i, H x i)) ⊓
  ((⨅ x, ⨅ i, ⨅ j, (R x x)ᶜ ⊔ ((H x i)ᶜ ⊔ ((H x j)ᶜ ⊔ Value.const P (i = j)))) ⊓
  ((⨅ x, ⨅ y, ⨅ z, (R x y)ᶜ ⊔ ((R y z)ᶜ ⊔ R x z)) ⊓
  ((⨅ x, ⨅ y, ⨅ i, ⨅ j, (R x y)ᶜ ⊔ ((H x i)ᶜ ⊔ ((H y j)ᶜ ⊔ (Value.const P (j < i))ᶜ))) ⊓
  ((⨅ y, ⨅ i, ⨅ j, (R y y)ᶜ ⊔ ((H y j)ᶜ ⊔ (((Value.const P (j < i))ᶜ)ᶜ ⊔
    (⨆ x, R x y ⊓ H x i)))) ⊓
  (⨅ x, ⨅ y, ⨅ z, ⨅ i, (R x z)ᶜ ⊔ ((R y z)ᶜ ⊔ ((H x i)ᶜ ⊔
    ((H y i)ᶜ ⊔ Value.const P (x = y))))))))))

def removed (H L : Graph P) (x : Level) : Value P :=
  ⨆ i, ⨆ j, H x j ⊓ (Value.const P (i < j) ⊓ L i x)

def output (R H L F : Graph P) : Value P :=
  (⨅ i, ⨅ x, ⨅ y, (L i x)ᶜ ⊔ ((L i y)ᶜ ⊔ (R x y ⊔ R y x))) ⊓
  ((⨅ i, ⨅ x, ⨅ j, (L i x)ᶜ ⊔ (⨆ y, L i y ⊓ H y j)) ⊓
  ((⨅ x, (R x x)ᶜ ⊔ (⨆ n, Value.const P (n < firstLimit) ⊓ F x n)) ⊓
    (⨅ x, ⨅ y, ⨅ n, (R x y)ᶜ ⊔ ((F x n)ᶜ ⊔ ((F y n)ᶜ ⊔
      (Value.const P (x = y) ⊔ (removed H L x ⊔ removed H L y)))))))

theorem valid_eq (s : Syntax.Lists.Slot → Graph P) (v : ℕ → Level) :
    eval s v Syntax.Lists.valid = valid (s (.inl 0)) (s (.inl 1)) := by
  rfl

theorem output_eq (s : Syntax.Lists.Slot → Graph P) (v : ℕ → Level) :
    eval s v Syntax.Lists.output =
      output (s (.inl 0)) (s (.inl 1)) (s (.inr 0)) (s (.inr 1)) := by
  rfl

variable {R H L F : Graph P} {p : P}

structure Facts (R H : Graph P) (p : P) : Prop where
  dom : ∀ x y, (R x y).atCond p → (R x x).atCond p ∧ (R y y).atCond p
  full : ∀ x, (R x x).atCond p → ∃ q ≤ p, ∃ i, (H x i).atCond q
  func : ∀ x i j, (R x x).atCond p → (H x i).atCond p → (H x j).atCond p → i = j
  trans : ∀ x y z, (R x y).atCond p → (R y z).atCond p → (R x z).atCond p
  mono : ∀ x y i j, (R x y).atCond p → (H x i).atCond p → (H y j).atCond p → i ≤ j
  pred : ∀ y i j, (R y y).atCond p → (H y j).atCond p → i ≤ j →
    ∃ q ≤ p, ∃ x, (R x y).atCond q ∧ (H x i).atCond q
  uniq : ∀ x y z i, (R x z).atCond p → (R y z).atCond p →
    (H x i).atCond p → (H y i).atCond p → x = y

theorem facts (h : (valid R H).atCond p) : Facts R H p := by
  simp only [valid,inf_at,all_at,imp_at,some_at] at h
  obtain ⟨d,f,a,t,m,b,u⟩ := h
  refine ⟨fun x y => d x y p le_rfl,fun x h => f x p le_rfl h p le_rfl,
    fun x i j h k l => a x i j p le_rfl h p le_rfl k p le_rfl l,
    fun x y z h k => t x y z p le_rfl h p le_rfl k,?_,?_,
    fun x y z i h k l o => u x y z i p le_rfl h p le_rfl k p le_rfl l p le_rfl o⟩
  · intro x y i j h k l
    exact le_of_not_gt (m x y i j p le_rfl h p le_rfl k p le_rfl l p le_rfl)
  · intro y i j h k l
    exact b y i j p le_rfl h p le_rfl k p le_rfl (fun _ _ => l.not_gt) p le_rfl

/-- Mask by the Boolean value of validity, retaining exactly the
pairs (height,node) forced to occur where validity holds. -/
def input (R H : Graph P) : Input P
  | .inl x => valid R H ⊓ (R x.2 x.2 ⊓ H x.2 x.1)
  | .inr (x,y) => valid R H ⊓ (R x.2 y.2 ⊓ (H x.2 x.1 ⊓ H y.2 y.1))

theorem live_iff (x : Node) : Live (input R H) p x ↔
    (valid R H).atCond p ∧ (R x.2 x.2).atCond p ∧ (H x.2 x.1).atCond p := Iff.rfl

theorem rel_iff (x y : Node) : Rel (input R H) p x y ↔
    (valid R H).atCond p ∧ (R x.2 y.2).atCond p ∧
    (H x.2 x.1).atCond p ∧ (H y.2 y.1).atCond p := Iff.rfl

theorem tree (R H : Graph P) : TreeLaw (input R H) where
  refl := by
    intro p x l
    obtain ⟨v,r,m⟩ := (live_iff _).mp l
    exact (rel_iff _ _).mpr ⟨v,r,m,m⟩
  dom := by
    intro p x y l
    obtain ⟨v,r,a,b⟩ := (rel_iff _ _).mp l
    obtain ⟨c,d⟩ := (facts v).dom _ _ r
    exact ⟨(live_iff _).mpr ⟨v,c,a⟩,(live_iff _).mpr ⟨v,d,b⟩⟩
  mono := by
    intro p x y l
    obtain ⟨v,r,a,b⟩ := (rel_iff _ _).mp l
    exact (facts v).mono _ _ _ _ r a b
  trans := by
    intro p x y z a b
    obtain ⟨v,f,u,_⟩ := (rel_iff _ _).mp a
    obtain ⟨_,g,_,w⟩ := (rel_iff _ _).mp b
    exact (rel_iff _ _).mpr ⟨v,(facts v).trans _ _ _ f g,u,w⟩
  unique := by
    intro p x y z a b e
    obtain ⟨v,f,u,_⟩ := (rel_iff _ _).mp a
    obtain ⟨_,g,w,_⟩ := (rel_iff _ _).mp b
    rw [← e] at w
    exact Prod.ext e ((facts v).uniq _ _ _ _ f g u w)
  pred := by
    intro p y l i le
    obtain ⟨v,d,h⟩ := (live_iff _).mp l
    obtain ⟨q,k,x,r,m⟩ := (facts v).pred _ _ _ d h le
    exact ⟨q,k,(i,x),rfl,(rel_iff _ _).mpr
      ⟨(valid R H).down k v,r,m,(H _ _).down k h⟩⟩

variable {W : Listing P} {A : P → Node → ℕ → Prop}

def listed (W : Listing P) : Graph P :=
  fun i x => Value.close fun p => ∃ j, W i p (j,x)

def painted (H : Graph P) (A : P → Node → ℕ → Prop) : Graph P :=
  fun x n => Value.close fun p => ∃ j k, (H x j).atCond p ∧ number k = n ∧ A p (j,x) k

theorem listed_at (w : Complete (input R H) W) {i j x : Level} (u : W i p (j,x)) :
    (listed W i x).atCond p :=
  fun q l => ⟨q,le_rfl,j,(w.entry i p _ u).down le_rfl l u⟩

theorem painted_at (c : Coloring (input R H) W A) {x j : Level} {k : ℕ}
    (m : (H x j).atCond p) (t : A p (j,x) k) : (painted H A x (number k)).atCond p :=
  fun q l => ⟨q,le_rfl,j,k,(H x j).down l m,rfl,c.down l t⟩

theorem removed_at (w : Complete (input R H) W) {x i j : Level}
    (m : (H x j).atCond p) (h : i < j) (u : W i p (j,x)) :
    (removed H (listed W) x).atCond p := by
  apply (some_at ..).mpr
  intro q l
  refine ⟨q,le_rfl,i,(some_at ..).mpr ?_⟩
  intro s k
  exact ⟨s,le_rfl,j,(H x j).down (k.trans l) m,h,
    (listed W i x).down (k.trans l) (listed_at w u)⟩

theorem survives_of_no_removal (w : Complete (input R H) W) {x j : Level}
    (b : Live (input R H) p (j,x)) (no : ∀ q ≤ p, ¬(removed H (listed W) x).atCond q) :
    Survives (input R H) W p (j,x) := by
  refine ⟨b,?_⟩
  intro i h q l u
  exact no _ l (removed_at w ((live_iff _).mp (b.down l)).2.2 h u)

theorem inject_number : Function.Injective number := by
  intro i j e
  apply Nat.cast_injective (R := Ordinal.{0})
  exact congrArg Subtype.val (Ordinal.ToType.mk.injective e)

/-- Simultaneous positive decisions. If neither endpoint can be
removed below this condition, both belong to the residual tree. -/
theorem separates (w : Complete (input R H) W) (c : Coloring (input R H) W A)
    {x y i j : Level} {k : ℕ} (r : Rel (input R H) p (i,x) (j,y))
    (u : A p (i,x) k) (v : A p (j,y) k) :
    (Value.const P (x = y) ⊔ (removed H (listed W) x ⊔ removed H (listed W) y)).atCond p := by
  intro q l
  by_cases m : ∃ s ≤ q, (removed H (listed W) x).atCond s ∨ (removed H (listed W) y).atCond s
  · obtain ⟨s,t,h⟩ := m
    exact ⟨s,t,.inr fun b f => ⟨b,le_rfl,h.imp (Value.down _ f) (Value.down _ f)⟩⟩
  · obtain ⟨a,b⟩ := (tree R H).dom (r.down l)
    have g := survives_of_no_removal w a (fun s t h => m ⟨s,t,.inl h⟩)
    have f := survives_of_no_removal w b (fun s t h => m ⟨s,t,.inr h⟩)
    exact ⟨q,le_rfl,.inl (congrArg Prod.snd (c.separates g f (r.down l)
      (c.down l u) (c.down l v)))⟩

theorem output_of_certificate (w : Complete (input R H) W) (c : Coloring (input R H) W A) :
    valid R H ≤ output R H (listed W) (painted H A) := by
  intro p h
  simp only [output,inf_at,all_at,imp_at,some_at]
  refine ⟨?_,?_,?_,?_⟩
  · intro i x y q _ m r k n s t
    obtain ⟨a,e,j,l⟩ := m s (t.trans k)
    obtain ⟨b,f,j',l'⟩ := n a (e.trans t)
    have d := w.entry i a _ l
    have u := d.down le_rfl f l
    refine ⟨b,f.trans e,?_⟩
    rcases le_total j j' with v|v
    · exact .inl ((rel_iff _ _).mp (d.chain f u l' v)).2.1
    · exact .inr ((rel_iff _ _).mp (d.chain f l' u v)).2.1
  · intro i x j q _ m r k
    obtain ⟨a,e,z,l⟩ := m r k
    have d := w.entry i a _ l
    obtain ⟨b,f,⟨t,y⟩,eq,u⟩ := d.dense a le_rfl j
    change t = j at eq
    subst t
    exact ⟨b,f.trans e,y,listed_at w u,((live_iff _).mp (d.live f u)).2.2⟩
  · intro x q l m r k
    obtain ⟨a,e,j,d⟩ := (facts ((valid R H).down (k.trans l) h)).full x ((R _ _).down k m)
    obtain ⟨b,f,n,v⟩ := c.dense a (j,x)
    exact ⟨b,f.trans e,number n,(finite_val _).mpr ⟨_,rfl⟩,painted_at c ((H _ _).down f d) v⟩
  · intro x y n q l r a e u b f v
    apply Value.regular
    intro z t
    obtain ⟨s,k,i,m,hx,hm,cm⟩ := u z (t.trans f)
    obtain ⟨w',k',j,m',hy,hn,cn⟩ := v s (k.trans t)
    have eq := inject_number (hm.trans hn.symm)
    subst m'
    have tq := k'.trans (k.trans (t.trans (f.trans e)))
    exact ⟨w',k'.trans k,separates w c ((rel_iff _ _).mpr
      ⟨(valid R H).down (tq.trans l) h,(R _ _).down tq r,(H _ _).down k' hx,hy⟩)
      (c.down k' cm) cn⟩

variable {τ : Cardinal.{0}} {D : Plan (Index τ) Label}

/-- One pair of names works below every condition where the two
input graphs describe a tree, including conditionally valid names. -/
theorem graphs (r : Result τ D) (R H : Graph (Full D)) :
    ∃ L F, valid R H ≤ output R H L F := by
  obtain ⟨W,A,w,c⟩ := r.phi _ (tree R H)
  exact ⟨listed W,painted H A,output_of_certificate w c⟩

theorem body (r : Result τ D) (u : Fin 2 → Graph (Full D)) :
    ∃ e : Fin 2 → Graph (Full D),
      eval (Sum.elim u e) (fun _ => firstLimit) Syntax.Lists.body = ⊤ := by
  obtain ⟨L,F,h⟩ := graphs r (u 0) (u 1)
  refine ⟨fun i => if i = 0 then L else F,?_⟩
  rw [Syntax.Lists.body,eval,valid_eq,output_eq]
  apply top_unique
  exact fun p _ => (imp_at ..).mpr (fun q _ => h q)


/-! ## Conditional trees on the original pair labels -/

theorem relabel : Nonempty (Level ≃ Node) := by
  apply Cardinal.eq.mp
  have lo := mk_le_of_injective (f := fun x : Level => ((x,x) : Node))
    (fun _ _ e => congrArg Prod.fst e)
  exact le_antisymm lo (nodes_small.trans_eq level_card.symm)

def orderOf (e : Level ≃ Node) (T : Input P) : Graph P :=
  fun x y => T (.inr (e x,e y))

/-- The height graph may be defined even on inactive labels, since
the bounded checks consult it only on the active diagonal. -/
def heightOf (P : Type) [Preorder P] (e : Level ≃ Node) : Graph P :=
  fun x i => Value.const P ((e x).1 = i)

theorem pair_valid (e : Level ≃ Node) {T : Input P} (h : TreeBelow T p) :
    (valid (orderOf e T) (heightOf P e)).atCond p := by
  simp only [valid,inf_at,all_at,imp_at,some_at,orderOf,heightOf,Value.const]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y q l r
    obtain ⟨u,v⟩ := h.dom l r
    exact ⟨h.refl l u,h.refl l v⟩
  · intro x q _ _ z _
    exact ⟨z,le_rfl,_,rfl⟩
  · intro x i j q _ _ a _ l b _ k
    exact l.symm.trans k
  · intro x y z q l r t k u
    exact h.trans (k.trans l) (Rel.down r k) u
  · rintro x y _ _ q l r a _ rfl b _ rfl t _
    exact (h.mono l r).not_gt
  · rintro y i _ q l r a k rfl b u g t v
    have lt : i ≤ (e y).1 := le_of_not_gt (g b le_rfl)
    have tq := v.trans (u.trans k)
    obtain ⟨z,f,x,d,w⟩ := h.pred (tq.trans l) ((h.dom l r).2.down tq) _ lt
    refine ⟨z,f,e.symm x,?_⟩
    rw [e.apply_symm_apply]
    exact ⟨w,d⟩
  · intro x y z i q l r a k u b _ f t _ g
    exact e.injective (h.unique (k.trans l) (Rel.down r k) u (f.trans g.symm))

theorem conditional (r : Result τ D) (e : Level ≃ Node) {p : Full D} {T : Input (Full D)}
    (h : TreeBelow T p) :
    ∃ L F, (output (orderOf e T) (heightOf (Full D) e) L F).atCond p := by
  obtain ⟨L,F,g⟩ := graphs r (orderOf e T) (heightOf _ e)
  exact ⟨L,F,g p (pair_valid e h)⟩

/-! ## Boolean evaluation of the compiled pure membership matrix -/

open scoped Flypitch bSet
open Continuum.SmallName Continuum.SmallName.Internal
open Continuum.Language (Matrix)
open Ordinal

variable [Nonempty P] {α S : Type}

def point (P : Type) [Preorder P] [Nonempty P] (i : Level) : Obj P := below P ω₁ i

def read (x : Obj P) : Graph P :=
  fun i j => bSet.pair (point P i) (point P j) ∈ᴮ x

def write (F : Graph P) : Obj P :=
  ((Coordinates.ord P ω₁).prod (Coordinates.ord P ω₁)).write (Function.uncurry F)

theorem read_write (F : Graph P) : read (write F) = F := by
  funext i j
  exact congrFun (((Coordinates.ord P ω₁).prod (Coordinates.ord P ω₁)).trace_write
    (Function.uncurry F)) (i,j)

theorem point_packed (P : Type) [Preorder P] [Nonempty P] (i : Level) :
    Packed ℵ₁ (point P i) := by
  apply Packed.ground_packed aleph0_lt_aleph_one.le
  exact (Ordinal.card_le_card i.toOrd.property.le).trans_eq (card_omega _)

theorem write_packed (F : Graph P) : Packed ℵ₁ (write F) :=
  Coordinates.packed_write aleph0_lt_aleph_one.le _ nodes_small
    (fun t => Packed.pair aleph0_lt_aleph_one.le (point_packed P t.1) (point_packed P t.2)) _

theorem point_eq (P : Type) [Preorder P] [Nonempty P] (i j : Level) :
    (point P i =ᴮ point P j) = Value.const P (i = j) := by
  apply Value.ext
  intro p
  exact ⟨(Coordinates.ord P ω₁).apart,fun e =>
    (show i = j from e) ▸ eq_refl _ p⟩

theorem point_lt (P : Type) [Preorder P] [Nonempty P] (i j : Level) :
    (point P i ∈ᴮ point P j) = Value.const P (i < j) := by
  apply Value.ext
  intro p
  exact ⟨fun e => ToType.mk.symm.lt_iff_lt.mp (lt_of_mem e),
    fun e => mem_lt (ToType.mk.symm.lt_iff_lt.mpr e) p⟩

theorem point_limit (P : Type) [Preorder P] [Nonempty P] :
    point P firstLimit = ground P ω := by
  simp [point,below,firstLimit,ToType.toOrd]

theorem lift_values (v : ℕ → α) (e : α → Obj P) {f : ℕ → Level}
    (h : ∀ k, e (v k) = point P (f k)) (i : ℕ) (x : Level) (k : ℕ) :
    Matrix.add e (point P x) (Function.update (some ∘ v) i none k) =
      point P (Function.update f i x k) := by
  by_cases eq : k = i <;> simp [eq,h]

theorem compile_ok (t : Q S) (s : S → Graph P) (m o : α) (r : S → α)
    (v : ℕ → α) (e : α → Obj P) (f : ℕ → Level) (hm : e m = ground P ω₁)
    (ho : e o = point P firstLimit) (hr : ∀ a, read (e (r a)) = s a)
    (hv : ∀ i, e (v i) = point P (f i)) :
    truth (t.compile m o r v) e = eval s f t := by
  induction t generalizing α f with
  | rel a i j => rw [Q.compile,truth_link,hv,hv,eval,← hr a]; rfl
  | eq i j => rw [Q.compile,truth,hv,hv,point_eq,eval]
  | lt i j => rw [Q.compile,truth,hv,hv,point_lt,eval]
  | fin i => rw [Q.compile,truth,hv,ho,point_lt,eval]
  | neg t ih => rw [Q.compile,truth,ih m o r v e f hm ho hr hv,eval]
  | and t u ih jh =>
    rw [Q.compile,truth,ih m o r v e f hm ho hr hv,jh m o r v e f hm ho hr hv,eval]
  | or t u ih jh =>
    rw [Q.compile,truth_or,ih m o r v e f hm ho hr hv,jh m o r v e f hm ho hr hv,eval]
  | imp t u ih jh =>
    rw [Q.compile,truth_imp,ih m o r v e f hm ho hr hv,jh m o r v e f hm ho hr hv,eval]
  | all i t ih =>
    rw [Q.compile,truth_all_family e m _ (point P) (hm.trans (ground_eq ..)),eval]
    exact iInf_congr fun x => ih (some m) (some o) (some ∘ r)
      (Function.update (some ∘ v) i none) (Matrix.add e (point P x))
      (Function.update f i x) hm ho hr (lift_values v e hv i x)
  | ex i t ih =>
    rw [Q.compile,truth_ex m _ e (point P) (hm.trans (ground_eq ..)),eval]
    exact iSup_congr fun x => ih (some m) (some o) (some ∘ r)
      (Function.update (some ∘ v) i none) (Matrix.add e (point P x))
      (Function.update f i x) hm ho hr (lift_values v e hv i x)

theorem domain_eq (cc : CCC P) (x : Obj P) :
    hereditary (ℵ_ 2) x = x ∈ᴮ Continuum.SmallName.domain ℵ₁ P := by
  simpa [Continuum.FiniteHeight.base] using
    Continuum.FiniteHeight.Template.Boolean.hereditary_eq (m := 1)
      (cc.collects (aleph0_le_aleph _)) x

/-- Arbitrary conditional members of H(ω₂) are locally equal to
packed names. This also covers a name for ω presented conditionally. -/
theorem omega_eq (cc : CCC P) (v : α → Obj P) (a : α)
    (m : (hereditary (ℵ_ 2) (v a)).atCond p)
    (h : (truth (Matrix.omega a) v).atCond p) : (v a =ᴮ point P firstLimit).atCond p := by
  classical
  rw [domain_eq cc] at m
  apply Value.regular
  intro q l
  obtain ⟨s,k,y,u,d⟩ := small_local aleph0_lt_aleph_one.le m q l
  let w := Function.update v a y
  have ew : w a = y := Function.update_self ..
  have eq (i : α) : (v i =ᴮ w i).atCond s := by
    by_cases t : i = a
    · rw [t,ew]
      exact d
    · rw [show w i = v i from Function.update_of_ne t _ _]
      exact eq_refl _ _
  have g := truth_subst (Matrix.omega a) (Value.down _ (k.trans l) h) eq
  have pack : Packed ℵ₁ (w a) := ew.symm ▸ u
  rw [truth_omega w a aleph0_lt_aleph_one.le (cc.collects aleph0_lt_aleph_one.le) pack,
    ew,← point_limit P] at g
  exact ⟨s,k,eq_trans d g⟩

variable {U E : Type} [Fintype U] [Fintype E]

def env (u : Option U → Obj P) (e : E → Obj P) : Unit ⊕ Option U ⊕ E → Obj P :=
  Sum.elim (fun _ => ground P ω₁) (Sum.elim u e)

def within {X : Type} (g : X → Obj P) : Value P :=
  ⨅ i, hereditary (ℵ_ 2) (g i)

/-- Both outer blocks range over arbitrary names in the Boolean
universe. The guard is defined by transitive covers and injections. -/
def sentence (P : Type) [Preorder P] [Nonempty P] (s : Syntax.Sentence U E) : Value P :=
  ⨅ u : Option U → Obj P, (within u)ᶜ ⊔
    ⨆ e : E → Obj P, within e ⊓ truth s.matrix (env u e)

theorem close_at (cc : CCC P) (t : Q (U ⊕ E)) (u : Option U → Obj P) (e : E → Obj P)
    (m : (within u).atCond p)
    (good : eval (Sum.elim (fun i => read (u (some i))) (fun i => read (e i)))
      (fun _ => firstLimit) t = ⊤) :
    (truth (Syntax.close t).matrix (env u e)).atCond p := by
  let a : Unit ⊕ Option U ⊕ E := .inr (.inl none)
  let b : Unit ⊕ Option U ⊕ E := .inl ()
  let r : U ⊕ E → Unit ⊕ Option U ⊕ E :=
    Sum.elim (fun i => .inr (.inl (some i))) (fun i => .inr (.inr i))
  let v := env u e
  let w := env (Matrix.add (fun i => u (some i)) (point P firstLimit)) e
  let M := t.compile b a r (fun _ => a)
  change (truth ((Matrix.omega a).imp M) v).atCond p
  rw [truth_imp,imp_at]
  intro q l h
  have small : (hereditary (ℵ_ 2) (v a)).atCond q :=
    (all_at ..).mp ((within u).down l m) none
  have d := omega_eq cc v a small h
  have g : truth M w = ⊤ := by
    refine (compile_ok t _ b a r (fun _ => a) w (fun _ => firstLimit) rfl rfl
      ?_ (fun _ => rfl)).trans good
    intro i
    cases i <;> rfl
  have positive : (truth M w).atCond q := by rw [g]; trivial
  refine truth_subst M positive ?_
  rintro (_|((_|i)|j))
  · exact eq_refl _ _
  · exact eq_flip d
  · exact eq_refl _ _
  · exact eq_refl _ _

theorem close_top (cc : CCC P) (t : Q (U ⊕ E))
    (g : ∀ u : U → Graph P, ∃ e : E → Graph P,
      eval (Sum.elim u e) (fun _ => firstLimit) t = ⊤) :
    sentence P (Syntax.close t) = ⊤ := by
  apply top_unique
  intro p _
  rw [sentence,all_at]
  intro u
  rw [imp_at]
  intro q _ m
  obtain ⟨e,ok⟩ := g (fun i => read (u (some i)))
  let w (i) := write (e i)
  have small : (within w).atCond q := by
    rw [within,all_at]
    intro i
    rw [domain_eq cc]
    exact (write_packed (e i)).in_domain aleph0_lt_aleph_one.le
      (cc.collects aleph0_lt_aleph_one.le) le_rfl q
  have h : (truth (Syntax.close t).matrix (env u w)).atCond q := by
    apply close_at cc t u w m
    simpa only [w,read_write] using ok
  exact (some_at ..).mpr fun s l => ⟨s,le_rfl,w,(within w).down l small,Value.down _ l h⟩

/-- Boolean truth of the very same matrix used by `Syntax.phi_iff`. -/
theorem literal (r : Result τ D) [Nonempty (Full D)] :
    sentence (Full D) Syntax.phi = ⊤ :=
  close_top r.ccc Syntax.Lists.body (body r)

/-- A nonempty ccc poset with the advertised continuum name bounds
and truth value ⊤ for the literal first sentence. -/
theorem first_boolean (small : NoSmallWeakKurepa) (reg : τ.IsRegular)
    (lt : ℵ₁ < τ) (pow : τ ^ ℵ₁ = τ) :
    ∃ D : Plan (Index τ) Label, ∃ _ : Nonempty (Full D),
      Result τ D ∧ sentence (Full D) Syntax.phi = ⊤ := by
  obtain ⟨D,r⟩ := first_forcing small reg lt pow
  let inst : Nonempty (Full D) := ⟨FS.empty D Set.univ⟩
  exact ⟨D,inst,r,literal r⟩

/-! ## Closed first-order interpretation in the Boolean model of ZFC -/

open Fol (bd_ex bd_and boolean_realize_sentence)

def layout : Unit ⊕ Option U ⊕ E → (Fin 2 ⊕ Option U) ⊕ E
  | .inl _ => .inl (.inl 1)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr j) => .inr j

/-- Slot 0 here is H(ω₂), slot 1 is ω₁. -/
def relative (s : Syntax.Sentence U E) : Matrix (Fin 2) :=
  (Matrix.block (Fintype.equivFin (Option U)) 0
    (Matrix.block (Fintype.equivFin E) (.inl 0) (s.matrix.rename layout)).neg).neg

def closed (s : Syntax.Sentence U E) : Fol.sentence L_ZFC :=
  bd_ex (bd_and (level 1 0)
    (bd_ex (bd_and (isDomain 0 1) (Translate.encode (relative s) id))))

/-- A finite tuple of arbitrary members of a Boolean family is locally
equal to a tuple indexed directly in the ground. -/
theorem local_tuple {I : Type} (a : I → Obj P) (x : E → Obj P)
    (m : ∀ i, (x i ∈ᴮ family a).atCond p) :
    ∃ q ≤ p, ∃ y : E → I, ∀ i, (x i =ᴮ a (y i)).atCond q := by
  classical
  have finite (t : Finset E) : ∃ q ≤ p, ∀ i ∈ t, ∃ j, (x i =ᴮ a j).atCond q := by
    induction t using Finset.induction_on with
    | empty => exact ⟨p,le_rfl,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨q,l,g⟩ := ih
      obtain ⟨r,k,j,e⟩ := (family_mem ..).mp (m i) q l
      refine ⟨r,k.trans l,?_⟩
      intro u h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨j,e⟩
      obtain ⟨b,d⟩ := g u h
      exact ⟨b,Value.down _ k d⟩
  obtain ⟨q,l,h⟩ := finite Finset.univ
  choose y e using fun i => h i (Finset.mem_univ i)
  exact ⟨q,l,y,e⟩

theorem relative_top (cc : CCC P) (s : Syntax.Sentence U E) (v : Fin 2 → Obj P)
    (d : v 0 = Continuum.SmallName.domain ℵ₁ P) (m : v 1 = ground P ω₁)
    (h : sentence P s = ⊤) : truth (relative s) v = ⊤ := by
  let a (t : Continuum.SmallName.Tree ℵ₁ P) := t.name.interpretation
  have fam : v 0 = family a := d
  rw [relative,truth,truth_block _ 0 _ v a fam,compl_iSup]
  apply top_unique
  intro p _
  rw [all_at]
  intro x
  let u := a ∘ x
  have uin : (within u).atCond p := by
    rw [within,all_at]
    intro i
    rw [domain_eq cc]
    exact family_entry a (x i) p
  have z : (sentence P s).atCond p := by rw [h]; trivial
  have main := (imp_at ..).mp ((all_at ..).mp z u) p le_rfl uin
  rw [truth,compl_compl,truth_block _ (Sum.inl 0) _ (Sum.elim v u) a fam,some_at]
  intro q l
  obtain ⟨r,k,e,inside,t⟩ := (some_at ..).mp main q l
  have ein (i) : (e i ∈ᴮ family a).atCond r := by
    have hw := (all_at ..).mp inside i
    rw [domain_eq cc] at hw
    exact hw
  obtain ⟨b,j,y,eq⟩ := local_tuple a e ein
  refine ⟨b,j.trans k,y,?_⟩
  rw [truth_rename]
  refine truth_subst s.matrix (Value.down _ j t) ?_
  rintro (_|(i|i))
  · change (ground P ω₁ =ᴮ v 1).atCond b
    rw [m]
    exact eq_refl _ _
  · exact eq_refl _ _
  · exact eq i

theorem closed_top (cc : CCC P) (s : Syntax.Sentence U E)
    (h : sentence P s = ⊤) :
    boolean_realize_sentence (_root_.V (Value P)) (closed s) = ⊤ := by
  unfold closed
  change evalF (P := P) DVec.nil _ = _
  rw [select _ (ground P (aleph (1 : ℕ)).ord) _ _
    (fun y => level_eq cc (DVec.cons y DVec.nil) 0 1)]
  have mu : (aleph (1 : ℕ)).ord = ω₁ := by simp [ord_aleph]
  rw [mu]
  have step (z : Obj P) :
      evalF (P := P) (DVec.cons z (DVec.cons (ground P ω₁) DVec.nil)) (isDomain 0 1) =
        z =ᴮ Continuum.SmallName.domain ℵ₁ P := by
    apply isDomain_eq aleph0_lt_aleph_one.le (cc.collects aleph0_lt_aleph_one.le)
    change ground P ω₁ = ground P (ℵ₁ : Cardinal.{0}).ord
    rw [ord_aleph]
  rw [select _ _ _ _ step]
  unfold evalF
  rw [Translate.encode_eq]
  exact relative_top cc s _ rfl rfl h

/-! ## Internal comparisons with the power set of ω -/

def continuumEq (P : Type) [Preorder P] [Nonempty P] (τ : Cardinal.{0}) : Value P :=
  let n := bSet.bv_powerset (ground P (ℵ₀ : Cardinal.{0}).ord)
  let k := ground P τ.ord
  Internal.compare n k ⊓ Internal.compare k n

/-- Every member of the internal power set is covered. Both comparisons
are witnessed by sets of ordered pairs in the Boolean universe. -/
theorem continuum_eq (r : Result τ D) [Nonempty (Full D)] :
    continuumEq (Full D) τ = ⊤ := by
  have b : #(Index ℵ₀ → Value (Full D)) ≤ τ := by
    have a := r.names
    rw [mk_arrow,Cardinal.mk_nat] at a
    rw [mk_arrow,mk_ord_toType]
    exact a
  obtain ⟨F,g⟩ := r.reals
  simp only [continuumEq,compare_upper (Continuum.Preparation.Enumerates.nice b),
    lower_of_reals (μ := ℵ₀) le_rfl F g,inf_top_eq]

theorem continuum_large (r : Result τ D) [Nonempty (Full D)] (big : ℵ_ 2 < τ) :
    boolean_realize_sentence (_root_.V (Value (Full D))) (atMost 2) = ⊥ := by
  let P := Full D
  obtain ⟨F,g⟩ := r.reals
  let A := Coordinates.ord P (ℵ₀ : Cardinal.{0}).ord
  obtain ⟨e⟩ : Nonempty (ℕ ↪ Index ℵ₀) :=
    (le_def _ _).mp (Cardinal.mk_nat.le.trans_eq (mk_ord_toType _).symm)
  let B (i : Index τ) := Function.extend e (F i) (fun _ => ⊥)
  let x (i : Index τ) := A.write (B i)
  have eq (i n) : (A.point (e n) ∈ᴮ x i) = F i n := by
    change A.trace (A.write (B i)) (e n) = _
    rw [A.trace_write]
    exact e.injective.extend_apply _ _ _
  apply bot_unique
  intro p h
  have yes : forcedAt p (atMost 2) := Continuum.Value.le_cone.mpr h
  have mem (i) : (x i ∈ᴮ bSet.bv_powerset bSet.omega).atCond p := by
    have a : (x i ∈ᴮ bSet.bv_powerset (ground P (ℵ₀ : Cardinal.{0}).ord)).atCond p := by
      rw [ground_eq]
      exact A.power _ p
    exact mem_subst (eq_refl _ _) (Continuum.Value.le_cone.mp
      (bSet.bv_powerset_congr (Continuum.Value.le_cone.mpr (eq_flip (omega_is_ground p))))) a
  have dis (i j) (q) (_ : q ≤ p) (u : (x i =ᴮ x j).atCond q) : i = j := by
    by_contra ne
    obtain ⟨t,l,n,a,b⟩ := g _ _ ne q
    rw [← eq i n] at a
    rw [← eq j n] at b
    exact b t le_rfl (mem_subst (eq_refl _ _) (Value.down _ l u) a)
  have bound := atMost_bound r.ccc yes x mem dis
  exact big.not_ge (by simpa [Index] using bound)

/-- An actual closed ZFC sentence for the interpretation of Φ over
H(ω₂), failure of the closed continuum bound, and both internal
cardinal comparisons with the chosen ordinal. -/
theorem first_closed (small : NoSmallWeakKurepa) (reg : τ.IsRegular)
    (lt : ℵ_ 2 < τ) (pow : τ ^ ℵ₁ = τ) :
    ∃ D : Plan (Index τ) Label, ∃ _ : Nonempty (Full D),
      CCC (Full D) ∧ #(Full D) ≤ τ ∧
      boolean_realize_sentence (_root_.V (Value (Full D))) (closed Syntax.phi) = ⊤ ∧
      boolean_realize_sentence (_root_.V (Value (Full D))) (atMost 2) = ⊥ ∧
      continuumEq (Full D) τ = ⊤ := by
  have h : (ℵ₁ : Cardinal.{0}) < ℵ_ 2 := aleph_lt_aleph.mpr one_lt_two
  obtain ⟨D,inst,r,v⟩ := first_boolean small reg (h.trans lt) pow
  exact ⟨D,inst,r.ccc,r.size,closed_top r.ccc _ v,continuum_large r lt,continuum_eq r⟩

/-- There is always a suitable length. Take the successor of 2^ℵ₁
and count functions by a strict bound on their ranges. -/
theorem has_length :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ ℵ_ 2 < τ ∧ τ ^ ℵ₁ = τ := by
  let κ : Cardinal.{0} := 2 ^ ℵ₁
  let τ := Order.succ κ
  have lt : ℵ₁ < κ := Cardinal.cantor _
  have reg : τ.IsRegular := isRegular_succ (aleph0_lt_aleph_one.le.trans lt.le)
  have high : ℵ_ 2 < τ := by
    have le := Order.succ_le_of_lt lt
    rw [succ_aleph,one_add_one_eq_two] at le
    exact le.trans_lt (Order.lt_succ _)
  have big : ℵ₁ < τ := lt.trans (Order.lt_succ _)
  have inf := aleph0_lt_aleph_one.le.trans big.le
  refine ⟨τ,reg,high,le_antisymm ?_ (self_le_power τ (one_lt_aleph0.le.trans
    aleph0_lt_aleph_one.le))⟩
  let X := Σ i : Index τ, Level → Set.Iio i
  let f (x : X) (a : Level) := (x.2 a).val
  have onto : Function.Surjective f := by
    intro g
    have nco : ¬IsCofinal (Set.range g) := by
      intro co
      have e := Order.cof_le co
      rw [Ordinal.cof_toType,reg.cof_ord] at e
      exact big.not_ge (e.trans (mk_range_le.trans_eq level_card))
    unfold IsCofinal at nco
    push Not at nco
    obtain ⟨i,h⟩ := nco
    exact ⟨⟨i,fun j => ⟨g j,h _ (Set.mem_range_self _)⟩⟩,rfl⟩
  have small (i : Index τ) : #(Level → Set.Iio i) ≤ τ := by
    rw [mk_arrow,level_card,Cardinal.lift_id,Cardinal.lift_id]
    have bound : #(Set.Iio i) ≤ κ := Order.lt_succ_iff.mp (Index.small i)
    have same : κ ^ ℵ₁ = κ := by rw [show κ = 2 ^ ℵ₁ from rfl,← power_mul,
      mul_eq_self aleph0_lt_aleph_one.le]
    exact (power_le_power_right bound).trans (same.le.trans (Order.le_succ κ))
  have bound := mk_le_of_surjective onto
  rw [mk_arrow,mk_ord_toType,level_card,Cardinal.lift_id,Cardinal.lift_id] at bound
  apply bound.trans
  unfold X
  rw [mk_sigma]
  apply (sum_le_sum _ (fun _ => τ) small).trans
  rw [sum_const,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType,mul_eq_self inf]

open Fol in
/-- Conditional non-derivability in the first-order proof system.
This uses Boolean soundness for ZFC. -/
theorem no_bound (small : NoSmallWeakKurepa) :
    ¬ (ZFC ⊢ₛ' (bd_imp (closed Syntax.phi) (atMost 2) : Fol.sentence L_ZFC)) := by
  intro pr
  obtain ⟨τ,reg,lt,pow⟩ := has_length
  obtain ⟨D,inst,_,_,h,n,_⟩ := first_closed small reg lt pow
  let p : Full D := FS.empty D Set.univ
  have a : forcedAt p (closed Syntax.phi) :=
    Continuum.Value.le_cone.mpr (by rw [h]; trivial)
  have b := Continuum.Value.le_cone.mp (modus pr a)
  rw [n] at b
  exact b

end
end Moore.PhiTree.Boolean
