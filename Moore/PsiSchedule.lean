import Moore.PsiLocal
import Moore.IterationSchedule

/-!
# Converting the guarded universal inputs into scheduled names

The iteration schedules graphs of ladder values on countable limits.
The sentence quantifies comparison cuts and its guard may hold only
below one condition. Read the cut of each row there, and mix in a
ground ladder elsewhere. Nonlimit rows retain even empty cuts.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at inf_at)
open scoped Classical

variable {P : Type} [Preorder P]

open Cardinal
open Moore.Iteration (Mu Addresses)
open Set (Ici)

variable {p : P} {t : Table P}

def point (i : Mu) : O := i.toOrd.val

theorem point_lt (i : Mu) : point i < ω₁ := i.toOrd.property.trans_eq (ord_aleph 1)

theorem points (i j : Mu) : point i < point j ↔ i < j := ToType.mk.symm.lt_iff_lt

theorem point_eq (i j : Mu) : point i = point j ↔ i = j :=
  (Subtype.val_injective.comp ToType.mk.symm.injective).eq_iff

def index {a : O} (h : a < ω₁) : Mu := ToType.mk ⟨a,h.trans_eq (ord_aleph 1).symm⟩

@[simp] theorem point_index {a : O} (h : a < ω₁) : point (index h) = a := by
  simp [point,index,ToType.toOrd]

@[simp] theorem index_point (i : Mu) : index (point_lt i) = i :=
  (point_eq _ _).mp (point_index _)

def number (n : O) : ℕ := Function.invFun (fun k : ℕ => (k : O)) n

@[simp] theorem number_nat (n : ℕ) : number n = n :=
  Function.leftInverse_invFun (Nat.cast_injective (R := O)) n

theorem all_inst {a x : O} (hx : x < a) {f : O → Value P}
    (h : (allO a f).atCond p) : (f x).atCond p := by
  simpa [grd,ToType.toOrd] using (allO_at ..).mp h (ToType.mk ⟨x,hx⟩)

theorem ex_inst {a : O} {f : O → Value P} (h : (exO a f).atCond p) :
    ∃ q ≤ p, ∃ x < a, (f x).atCond q := by
  obtain ⟨q,k,i,u⟩ := (some_at ..).mp h p le_rfl
  exact ⟨q,k,_,i.toOrd.property,u⟩

theorem limit_at {d : O} (lt : d < ω₁) (h : Order.IsSuccLimit d) (p : P) :
    (lim d).atCond p := by
  refine ⟨exO_at (omega_pos 1) h.pos,(allO_at ..).mpr fun i => (imp_at ..).mpr ?_⟩
  intro q l e
  exact exO_at ((h.succ_lt e).trans lt) ⟨Order.lt_succ _,h.succ_lt e⟩

def cut (t : Table P) : Iteration.Table P :=
  fun a => allO ω₁ fun x => agree (t (point a.1) a.2.1 x) (less (point a.2.2) x)

theorem cut_iff {d i : Mu} {n : ℕ} (c : (cut t (d,n,i)).atCond p) {x : O} (hx : x < ω₁) :
    (t (point d) n x).atCond p ↔ point i < x := by
  have h := all_inst hx c
  exact ⟨(imp_at ..).mp h.1 p le_rfl,(imp_at ..).mp h.2 p le_rfl⟩

/-- Positive comparisons densely admit a witnessing threshold. -/
theorem threshold (h : (admissible (tab t)).atCond p) (d : Mu) (n : ℕ) {x : O}
    (hx : x < ω₁) (u : (t (point d) n x).atCond p) :
    ∃ q ≤ p, ∃ i : Mu, (cut t (d,n,i)).atCond q ∧ point i < x := by
  have a := all_inst (natCast_lt_omega0 n) (all_inst (point_lt d) h.1)
  obtain ⟨q,l,z|z⟩ := a p le_rfl
  · exact (all_inst hx z q le_rfl (Value.down _ l u)).elim
  obtain ⟨r,k,y,hy,z⟩ := ex_inst z
  have v : (cut t (d,n,index hy)).atCond r := by
    unfold cut
    simp only [point_index]
    exact z
  exact ⟨r,k.trans l,_,v,(cut_iff v hx).mp (Value.down _ (k.trans l) u)⟩

def atPoint (C : Iteration.Table P) (p : P) : Prop :=
  ∀ δ : Mu, Order.IsSuccLimit (point δ) →
    (∀ n, (⨆ i, C (δ,n,i)).atCond p) ∧
    (∀ n i j, (C (δ,n,i)).atCond p → (C (δ,n,j)).atCond p → i = j) ∧
    (∀ n i, (C (δ,n,i)).atCond p → i < δ) ∧
    (∀ n m, n < m → ∀ i j, (C (δ,n,i)).atCond p → (C (δ,m,j)).atCond p → i < j) ∧
    ∀ b < δ, (⨆ n, ⨆ i : Ici b, C (δ,n,i.val)).atCond p

theorem cut_valid (h : (admissible (tab t)).atCond p) : atPoint (cut t) p := by
  intro d hd
  have good := (imp_at ..).mp (all_inst (point_lt d) h.2) p le_rfl (limit_at (point_lt d) hd p)
  have pos (n : ℕ) : (t (point d) n (point d)).atCond p :=
    all_inst (natCast_lt_omega0 n) good.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,i,z,_⟩ := threshold (Value.down _ l h) d n (point_lt d) (Value.down _ l (pos n))
    exact ⟨r,k,i,z⟩
  · intro n i j a b
    apply le_antisymm
    · by_contra! u
      have v := (cut_iff b (point_lt i)).mpr ((points ..).mpr u)
      exact lt_irrefl _ ((cut_iff a (point_lt i)).mp v)
    · by_contra! u
      have v := (cut_iff a (point_lt j)).mpr ((points ..).mpr u)
      exact lt_irrefl _ ((cut_iff b (point_lt j)).mp v)
  · intro n i a
    exact (points ..).mp ((cut_iff a (point_lt d)).mp (pos n))
  · intro n m nm i j a b
    have inc := all_inst (natCast_lt_omega0 m) (all_inst (natCast_lt_omega0 n) good.2.1)
    obtain ⟨q,l,x,hx,u,v⟩ := ex_inst ((imp_at ..).mp inc p le_rfl (Nat.cast_lt.mpr nm))
    have ix := (cut_iff (Value.down _ l a) hx).mp u
    have xj : x ≤ point j := le_of_not_gt fun e =>
      v q le_rfl ((cut_iff (Value.down _ l b) hx).mpr e)
    exact (points ..).mp (ix.trans_le xj)
  · intro b bd
    have high := (imp_at ..).mp (all_inst (point_lt b) good.2.2) p le_rfl ((points ..).mpr bd)
    apply (some_at ..).mpr
    intro q l
    obtain ⟨r,k,m,hm,y⟩ := ex_inst (Value.down _ l high)
    obtain ⟨n,rfl⟩ := lt_omega0.mp hm
    obtain ⟨s,j,i,z,_⟩ := threshold (Value.down _ (k.trans l) h) d n (point_lt d)
      (Value.down _ (k.trans l) (pos n))
    have bi : b ≤ i := le_of_not_gt fun e =>
      y s j ((cut_iff z (point_lt b)).mpr ((points ..).mpr e))
    exact ⟨s,j.trans k,n,le_iSup (fun x : Ici b => cut t (d,n,x.val)) ⟨i,bi⟩ _ z⟩

theorem exists_ladder (P : Type) [Preorder P] : ∃ C : Iteration.Table P, Iteration.Ladder C := by
  obtain ⟨A,h⟩ := Moore.ladder_exists
  let C : Iteration.Table P := fun a => Value.const P (A (point a.1) a.2.1 = point a.2.2)
  refine ⟨C,?_⟩
  intro d hd p
  obtain ⟨inc,lt,high⟩ := h _ (point_lt d) hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    let i := index ((lt n).trans (point_lt d))
    exact le_iSup (fun j => C (d,n,j)) i p (point_index ((lt n).trans (point_lt d))).symm
  · intro n i j a b
    exact (point_eq i j).mp (Eq.trans (Eq.symm a) b)
  · intro n i a
    exact (points ..).mp (lt_of_eq_of_lt (Eq.symm a) (lt n))
  · intro n m u i j a b
    exact (points ..).mp (lt_of_eq_of_lt (Eq.symm a) ((inc u).trans_eq b))
  · intro b u
    obtain ⟨n,v⟩ := high _ ((points ..).mpr u)
    let i := index ((lt n).trans (point_lt d))
    have bi : b ≤ i := le_of_not_gt fun e =>
      (points ..).mpr e |>.not_ge (v.trans_eq (point_index ((lt n).trans (point_lt d))).symm)
    apply le_iSup (fun n => ⨆ i : Ici b, C (d,n,i.val)) n
    exact le_iSup (fun i : Ici b => C (d,n,i.val)) ⟨i,bi⟩ p (point_index ((lt n).trans (point_lt d))).symm

theorem atPoint.change {C D : Iteration.Table P} (h : atPoint C p)
    (e : ∀ a, Stable p (C a) (D a)) : atPoint D p := by
  intro d hd
  obtain ⟨total,one,low,inc,high⟩ := h d hd
  have old (a : Addresses) : (D a).atCond p → (C a).atCond p := (e a p le_rfl).mpr
  exact ⟨fun n => (Stable.ex (fun i => e (d,n,i)) p le_rfl).mp (total n),
    fun _ _ _ a b => one _ _ _ (old _ a) (old _ b),fun _ _ a => low _ _ (old _ a),
    fun _ _ u _ _ a b => inc _ _ u _ _ (old _ a) (old _ b),
    fun b z => (Stable.ex (fun n => Stable.ex (fun i : Ici b => e (d,n,i.val)))
      p le_rfl).mp (high b z)⟩

theorem ladder_of_dense {C : Iteration.Table P}
    (h : ∀ p : P, ∃ q ≤ p, atPoint C q) : Iteration.Ladder C := by
  intro d hd p
  have localAt (q : P) := (h q).choose_spec.2 d hd
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n
    exact Value.regular _ fun q _ => ⟨_,(h q).choose_spec.1,(localAt q).1 n⟩
  · intro n i j a b
    have l := (h p).choose_spec.1
    exact (localAt p).2.1 n i j (Value.down _ l a) (Value.down _ l b)
  · intro n i a
    exact (localAt p).2.2.1 n i (Value.down _ (h p).choose_spec.1 a)
  · intro n m e i j a b
    have l := (h p).choose_spec.1
    exact (localAt p).2.2.2.1 n m e i j (Value.down _ l a) (Value.down _ l b)
  · intro b e
    exact Value.regular _ fun q _ => ⟨_,(h q).choose_spec.1,(localAt q).2.2.2.2 b e⟩

def mix (a x y : Value P) : Value P := (a ⊓ x) ⊔ (aᶜ ⊓ y)

theorem mix_left {a : Value P} (h : a.atCond p) (x y : Value P) :
    Stable p x (mix a x y) := by
  intro q k
  have u := Value.down _ k h
  exact ⟨fun z => le_sup_left (a := a ⊓ x) (b := aᶜ ⊓ y) q ⟨u,z⟩,
    fun z => x.regular fun r l => by
      obtain ⟨s,m,⟨_,b⟩|⟨f,_⟩⟩ := z r l
      · exact ⟨s,m,b⟩
      · exact (f s le_rfl (Value.down _ (m.trans l) u)).elim⟩

theorem mix_right {a : Value P} (h : aᶜ.atCond p) (x y : Value P) :
    Stable p y (mix a x y) := by
  have e : mix a x y = mix aᶜ y x := by rw [mix,mix,compl_compl,sup_comm]
  rw [e]
  exact mix_left h y x

theorem schedule_ladder (t : Table P) :
    ∃ C : Iteration.Table P, Iteration.Ladder C ∧
      ∀ p, (admissible (tab t)).atCond p → ∀ a, Stable p (cut t a) (C a) := by
  obtain ⟨D,hd⟩ := exists_ladder P
  let a := admissible (tab t)
  let C : Iteration.Table P := fun i => mix a (cut t i) (D i)
  refine ⟨C,ladder_of_dense ?_,fun _ h _ => mix_left h _ _⟩
  intro q
  obtain ⟨r,k,u|u⟩ := a.casesAt q
  · exact ⟨r,k,(cut_valid u).change (fun _ => mix_left u _ _)⟩
  · have f : atPoint D r := fun δ h => hd δ h r
    exact ⟨r,k,f.change (fun _ => mix_right u _ _)⟩

def comparisons (C : Iteration.Table P) (d n x : O) : Value P :=
  if h : d < ω₁ then ⨆ i, C (index h,number n,i) ⊓ less (point i) x else ⊥

theorem comparisons_stable (h : (admissible (tab t)).atCond p) {C : Iteration.Table P}
    (e : ∀ a, Stable p (cut t a) (C a)) (d n x : O) (hd : d < ω₁) (hn : n < ω) (hx : x < ω₁) :
    Stable p (t d n x) (comparisons C d n x) := by
  obtain ⟨m,rfl⟩ := lt_omega0.mp hn
  rw [comparisons,dite_eq_left hd,number_nat]
  intro q l
  constructor
  · intro a
    apply (some_at ..).mpr
    intro r k
    have b : (t (point (index hd)) m x).atCond r := by
      rw [point_index]
      exact Value.down _ k a
    obtain ⟨s,j,i,c,u⟩ := threshold (Value.down _ (k.trans l) h) (index hd) m hx b
    exact ⟨s,j,i,(e _ s (j.trans (k.trans l))).mp c,u⟩
  · intro a
    apply Value.regular
    intro r k
    obtain ⟨s,j,i,c,u⟩ := (some_at ..).mp a r k
    have z := (cut_iff ((e _ s (j.trans (k.trans l))).mpr c) hx).mpr u
    rw [point_index] at z
    exact ⟨s,j,z⟩

def letters (r : ℕ → Value P) : Word P := fun n => r (number n)

def digits (r : Word P) : ℕ → Value P := fun n => r n

theorem letters_stable (r : Word P) (p : P) (n : O) (hn : n < ω) :
    Stable p (r n) (letters (digits r) n) := by
  obtain ⟨k,rfl⟩ := lt_omega0.mp hn
  rw [letters,number_nat]
  exact Stable.refl p _

/-- Supply only for the precise types of names reached by
`Iteration.schedule_pair`. This hypothesis is independent of the
compiled formula, universal set names, and conditional guard. -/
def ScheduledSupply (P : Type) [Preorder P] (θ : Cardinal.{0}) : Prop :=
  ∀ (r : ℕ → Value P) (C : Iteration.Table P), Iteration.Ladder C →
    ∀ p : P, ∃ q ≤ p, ∃ a b c : O, ω₁ < a ∧ a < b ∧ b < c ∧ c < θ.ord ∧
      ∃ (key : Word P) (w : Data P),
        let g := data (tab (comparisons C)) (unary (letters r)) (unary key) w
        (filtration g a b c).atCond q ∧ (limits g a b c).atCond q ∧
        (main g).atCond q ∧ (sides g).atCond q

variable {θ τ : Cardinal.{0}}

theorem supply (s : ScheduledSupply P θ) : Supply P θ := by
  intro t r p h
  obtain ⟨C,hC,e⟩ := schedule_ladder t
  obtain ⟨q,k,a,b,c,ha,hb,hc,lt,key,w,f,l,m,x⟩ := s (digits r) C hC p
  have z := data_determination (comparisons_stable h (e p h))
    (letters_stable r p) (unary key) w
  refine ⟨q,k,a,b,c,ha,hb,hc,lt,key,w,f,(z.bounds a b c q k).mpr l,m,?_⟩
  exact (sides_stable (t := t) (u := comparisons C) (letters_stable r p)
    (unary key) w q k).mpr x

open scoped Flypitch bSet
open Moore.PhiTree.Boolean (closed continuumEq)
open Continuum.SmallName.Internal (atMost)

theorem scheduled_closed [Nonempty P] (o : Iteration.Outcome P θ τ) (lt : θ < τ)
    (s : ScheduledSupply P θ) :
    Fol.boolean_realize_sentence (_root_.V (Value P)) (closed Syntax.psi) = ⊤ ∧
    Fol.boolean_realize_sentence (_root_.V (Value P)) (atMost 2) = ⊥ ∧
    continuumEq P τ = ⊤ :=
  closed_psi_and_large o lt (supply s)


end
end Moore.PsiBool
