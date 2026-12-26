import PaperII.HighPathComparison

/-!
# Boolean presentation of an arbitrary key

Even bits of the target are ground order comparisons. Odd bits are
the actual Boolean values of key membership. No countable target
has to be decided by one condition.
-/
namespace PaperII.HighPath
open Moore Moore.Reading Moore.PsiBool Moore.Branches Cardinal Ordinal Set
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at)
open scoped Classical
noncomputable section
namespace Display
open NamedGame
variable {P : Type} [Preorder P] {p q : P} {X : Type} {a b c : O}
    {K : Game.Cuts a b c} {C : Iteration.Table P}

namespace Screen
variable (R : Screen P X K C) {i j : Level} {x y : X}

open Reading.Check.Arithmetic
theorem add_at (i j k : ℕ) (p : P) :
    Local p (R.g 17 [i,j,k]) (graph (static 17) i j k) := Series.static_at 17 i j k p

theorem mul_at (i j k : ℕ) (p : P) :
    Local p (R.g 18 [i,j,k]) (graph (static 18) i j k) := Series.static_at 18 i j k p

theorem pairing_at (i j k : ℕ) (p : P) :
    Local p (pairing R.g i j k) (Pairing (graph (static 17)) (graph (static 18)) i j k) := by
  refine Local.or ((Local.ltN p i j).and (Local.exN ?_))
    ((Local.ltN p i j).neg.and (Local.exN ?_))
  · exact fun v => (R.mul_at _ _ _ _).and (R.add_at _ _ _ _)
  exact fun v => Local.exN fun w => (R.mul_at _ _ _ _).and
    ((R.add_at _ _ _ _).and (R.add_at _ _ _ _))

theorem even_at (i j k : ℕ) (p : P) :
    Local p (even R.g i j k) (2 * Nat.pair i j = k) := by
  apply Local.cast _ (even_iff Series.laws i j k)
  exact Local.exN fun v => (R.pairing_at i j v p).and (R.add_at _ _ _ _)

theorem odd_at (j k : ℕ) (p : P) :
    Local p (odd R.g j k) (2 * j + 1 = k) := by
  apply Local.cast _ (odd_iff Series.laws j k)
  exact Local.exN fun v => (R.add_at j j v p).and (next_local p v k)


def Presents (x : X) :=
  (∀ n, R.enum x n < R.stream.ht x) ∧
  (∀ i < R.stream.ht x, ∃ n, R.enum x n = i) ∧
  (∀ m n, R.enum x m = R.enum x n → m = n) ∧
  (∀ m n, R.word x (2 * Nat.pair m n) = Value.const P (R.enum x m < R.enum x n)) ∧
  (∀ n, R.word x (2 * n + 1) = R.key (lv (R.enum x n)))

theorem present_bit {p q : P} (s : R.stream.pick i p x) (l : q ≤ p)
    (N : ℕ) {F : O → Value P} (k : ∀ n : ℕ, Local q (F n) (N = n))
    {V : Value P} (e : Stable q V (R.word x N)) :
    (agree V (exO ω fun n => F n ⊓ R.g 14 [lv i,n])).atCond q := by
  refine ⟨(imp_at ..).mpr ?_,(imp_at ..).mpr ?_⟩
  · intro t g a
    exact exO_at (natCast_lt_omega0 N)
      ⟨(k N _ g).mpr rfl,(R.bit_at s N _ (g.trans l)).mpr ((e _ g).mp a)⟩
  intro t g a
  apply Value.regular
  intro r u
  obtain ⟨w,h,n,m,f,b⟩ := ex_inst (Value.down _ u a)
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  have z := h.trans (u.trans g)
  obtain rfl := (k n _ z).mp f
  exact ⟨_,h,(e _ z).mpr ((R.bit_at s N _ (z.trans l)).mp b)⟩

theorem present_at (e : R.Presents x) (s : R.stream.pick i p x) :
    (present R.g (lv i) (lv (R.stream.ht x))).atCond p := by
  obtain ⟨bound,onto,inj,ord,key⟩ := e
  refine ⟨all_num.mpr fun n => all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_lv.mpr fun j => (imp_at ..).mpr ?_,
    all_num.mpr fun m => all_num.mpr fun n => all_lv.mpr fun j =>
      (imp_at ..).mpr fun q l u => (imp_at ..).mpr ?_,
    all_num.mpr fun m => all_num.mpr fun n => all_lv.mpr fun j => all_lv.mpr fun k =>
      (imp_at ..).mpr fun q l u => (imp_at ..).mpr ?_,
    all_num.mpr fun n => all_lv.mpr fun j => (imp_at ..).mpr ?_⟩
  · intro q l e
    obtain rfl := (R.enum_at s n j q l).mp e
    exact (lv_ord ..).mpr (bound n)
  · intro q l e
    obtain ⟨n,b⟩ := onto j ((lv_ord ..).mp e)
    exact exO_at (natCast_lt_omega0 n) ((R.enum_at s n j q l).mpr b)
  · intro r k e
    have a := (R.enum_at s n j q l).mp u
    have b := (R.enum_at s m j r (k.trans l)).mp e
    exact (Local.eqN r m n).of (inj m n (b.trans a.symm))
  · intro r d e
    obtain rfl := (R.enum_at s m j q l).mp u
    obtain rfl := (R.enum_at s n k r (d.trans l)).mp e
    apply R.present_bit s (d.trans l) (2 * Nat.pair m n) (fun t => R.even_at m n t r)
    rw [ord m n]
    exact fun _ _ => lv_ord ..
  · intro q l e
    obtain rfl := (R.enum_at s n j q l).mp e
    apply R.present_bit s l (2 * n + 1) (fun t => R.odd_at n t q)
    rw [key n]
    exact Stable.refl _ _

theorem limit (l : Reading.Limit i) (s : R.stream.pick i p x) :
    Order.IsSuccLimit (lv (R.stream.ht x)) := by
  have h := (R.valid l s _ (show otp (R.node x) ω₁ ∈ Menu.rows K (R.node x)
    by simp [Menu.rows])).2
  rw [(R.good x).mu.length,R.height] at h
  exact h

theorem limits_at (h : Iteration.Ladder C)
    (good : ∀ x, Order.IsSuccLimit (lv (R.stream.ht x)) → R.Presents x) (p : P) : (PsiBool.limits R.g a b c).atCond p := by
  refine all_lv.mpr fun δ => (imp_at ..).mpr ?_
  intro q _ e
  have lim := (Local.limit q δ).get e
  apply Value.regular
  intro r _
  obtain ⟨s,l,y,Y⟩ := R.stream.total δ r
  obtain ⟨u,w,t,lt,tail⟩ := R.tail lim Y
  have m := R.stream.lower w Y
  have hy := R.limit lim m
  refine ⟨u,w.trans l,exO_at (lv_lt (R.stream.ht y)) ⟨(R.mu_at m _).of rfl,
    ladder_at h (lv_lt _) hy u,R.present_at (good _ hy) m,exO_at (lv_lt t)
      ⟨(lv_ord ..).mpr lt,all_lv.mpr fun j => (imp_at ..).mpr fun v k d =>
        (imp_at ..).mpr ?_⟩⟩⟩
  intro z g j'
  have jd := (Local.lt v j δ).get d
  have tj := (Local.lt z t j).get j'
  refine R.local_row j fun x h' b X => ?_
  have xu := h'.trans (g.trans k)
  apply Value.regular
  intro v d
  obtain ⟨w,l,e⟩ := tail v (d.trans xu) j jd tj b (R.stream.lower d X)
  exact ⟨w,l,R.comparison_at h (R.stream.lower (l.trans d) X)
    (R.stream.lower (l.trans (d.trans xu)) m) jd lim e⟩

theorem reads {θ : Cardinal.{0}} (h : Iteration.Ladder C)
    (good : ∀ x, Order.IsSuccLimit (lv (R.stream.ht x)) → R.Presents x)
    (ha : ω₁ < a) (ab : a < b) (bc : b < c) (lt : c < θ.ord) :
    Reads θ R.key C :=
  fun p => ⟨p,le_rfl,a,b,c,ha,ab,bc,lt,R.answers,R.filtration_at p,R.limits_at h good p⟩

end Screen

def target (key : PsiBool.Word P) (enum : I → ℕ → I) (i : I) (k : ℕ) :=
  if k % 2 = 0 then
    Value.const P (enum i (Nat.unpair (k/2)).1 < enum i (Nat.unpair (k/2)).2)
  else key (lv (enum i (k/2)))

theorem reads {θ : Cardinal.{0}} (h : HighPath.Answers P θ) (key : PsiBool.Word P)
    (good : Iteration.Ladder C) : Reads θ key C := by
  obtain ⟨t,w⟩ := Coding.targets ∅
  have list (i : I) : ∃ f : ℕ → I, Order.IsSuccLimit (lv i) →
      Check.Presentation i (t (lv i)) ∅ f := by
    by_cases l : Order.IsSuccLimit (lv i)
    · have k := w _ (lv_lt i) l
      have e : Check.index (lv i) = i := lv_inj (Check.index_val (lv_lt i))
      rw [e] at k
      exact ⟨_,fun _ => k.choose_spec⟩
    exact ⟨fun _ => i,fun m => (l m).elim⟩
  choose f F using list
  let V := target key f
  obtain ⟨a,b,c,ha,ab,bc,s,K,⟨U⟩⟩ := h (Sample.single good V)
  have serves : U.Serves C := fun l y =>
    ⟨_,le_rfl,0,Sample.aligns good V (U.valid l y) _⟩
  let R := display U good serves key f
  refine R.reads good ?_ ha ab bc (lt_ord.mpr s)
  intro x l
  obtain ⟨b,o,i,_⟩ := F _ l
  refine ⟨b,o,i,?_,?_⟩
  · intro m n
    change target key f (R.stream.ht x) (2 * Nat.pair m n) = _
    rw [target,ite_eq_left (by omega),Nat.mul_div_cancel_left _ (by decide),Nat.unpair_pair]
    rfl
  intro n
  change target key f (R.stream.ht x) (2 * n + 1) = _
  rw [target,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]
  rfl

end Display

end
end PaperII.HighPath
