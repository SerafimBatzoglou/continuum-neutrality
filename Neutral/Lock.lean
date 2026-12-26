import Neutral.ReadValue
import Moore.PsiScan

/-! The pins of a condition are its decided entries. Below any condition
a finite prefix can be locked up to any prescribed smaller ordinal.
All pins of one row agree with the sample almost everywhere. -/
namespace Neutral.Random
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory Set
open Continuum (Value)
open Continuum.Value (some_at)
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {T : Iteration.Table (Condition μ)} {C : Ω → LadderTable} {p q : Condition μ}
  {d γ : O} {a b c : O} {X Y : Set c.ToType}

def Link (T : Iteration.Table (Condition μ)) (C : Ω → LadderTable) : Prop :=
  ∀ d, ∀ hd : d < ω₁, Order.IsSuccLimit d → ∀ n y, point y < d →
    Represents (T (index hd,n,y)) {x | C x d n = point y}

def pins (T : Iteration.Table (Condition μ)) (p : Condition μ) : Mark :=
  fun d n x => ∃ hd : d < ω₁, ∃ y, point y = x ∧ (T (index hd,n,y)).atCond p

theorem sound (T : Iteration.Table (Condition μ)) (p : Condition μ) :
    SoundMark T p (pins T p) := by
  rintro _ _ _ _ _ ⟨_,y,e,v⟩
  exact ⟨y,e,v⟩

theorem pins_agree (h : Iteration.Ladder T) (l : Link T C) (p : Condition μ)
    (u : Compact.ValidIndex d) : Holds p fun x => Mark.Agrees (pins T p) (C x) d := by
  have lim : Order.IsSuccLimit (point (index u.1)) := by rw [point_index]; exact u.2
  apply ae_all_iff.mpr
  intro n
  by_cases a : ∃ ξ, pins T p d n ξ
  · obtain ⟨ξ,hd,y,rfl,v⟩ := a
    have low : point y < d := ((points ..).mpr ((h _ lim p).2.2.1 _ _ v)).trans_eq (point_index _)
    have eq := (represents_iff (l _ hd u.2 n y low) (p := p)).mp v
    refine Filter.Eventually.mono eq ?_
    rintro x e _ ⟨_,z,rfl,w⟩
    exact e.trans (congrArg point ((h _ lim p).2.1 n y z v w))
  exact Filter.Eventually.of_forall fun _ ξ e => (a ⟨ξ,e⟩).elim

theorem decide_initial (h : Iteration.Ladder T) (p : Condition μ) (u : Compact.ValidIndex d) (k : ℕ) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ j ≤ k, ∃ ξ, pins T r d j ξ := by
  have lim : Order.IsSuccLimit (point (index u.1)) := by rw [point_index]; exact u.2
  induction k generalizing p with
  | zero =>
    obtain ⟨q,m,y,t⟩ := (some_at ..).mp ((h _ lim p).1 0) p le_rfl
    refine ⟨q,m,fun r a j b => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero b
    exact ⟨_,u.1,y,rfl,Value.down _ a t⟩
  | succ k ih =>
    obtain ⟨q,m,y,t⟩ := (some_at ..).mp ((h _ lim p).1 (k+1)) p le_rfl
    obtain ⟨r,b,g⟩ := ih q
    refine ⟨r,b.trans m,fun s c j e => ?_⟩
    rcases e.eq_or_lt with rfl|z
    · exact ⟨_,u.1,y,rfl,Value.down _ (c.trans b) t⟩
    exact g _ c _ (Nat.le_of_lt_succ z)

theorem lock (h : Iteration.Ladder T) (p : Condition μ)
    (u : Compact.ValidIndex d) (lo : γ < d) :
    ∃ q ≤ p, ∀ r ≤ q, Mark.Locked (pins T r) d γ := by
  have lim : Order.IsSuccLimit (point (index u.1)) := by rw [point_index]; exact u.2
  let b := index (lo.trans u.1)
  have bd : b < index u.1 := (points ..).mp (by simp only [b,point_index]; exact lo)
  obtain ⟨q,m,k,a⟩ := (some_at ..).mp ((h _ lim p).2.2.2.2 b bd) p le_rfl
  obtain ⟨r,n,i,v⟩ := (some_at ..).mp a q le_rfl
  obtain ⟨s,e,all⟩ := decide_initial h r u k
  refine ⟨s,e.trans (n.trans m),fun t w => ⟨k,?_,all t w⟩⟩
  have high : γ ≤ point i.val := by
    rw [← point_index (lo.trans u.1)]
    exact le_of_not_gt fun z => i.property.not_gt ((points ..).mp z)
  have j := all t w k le_rfl
  have g : ∀ x, pins T t d k x → γ ≤ x := by
    rintro _ ⟨_,y,rfl,f⟩
    rwa [← (h _ lim t).2.1 k i.val y (Value.down _ (w.trans e) v) f]
  simpa only [Mark.guess,dite_eq_left j] using g _ j.choose_spec

theorem lock_projection (h : Iteration.Ladder T) (p : Condition μ)
    (u : Compact.ValidIndex (otp Y a)) (low : CutBound X Y a) :
    ∃ q ≤ p, ∀ r ≤ q, Mark.Locks (pins T r) X Y a := by
  obtain ⟨y,hy,g⟩ := low
  obtain ⟨q,m,w⟩ := lock h p u (rank_lt hy)
  exact ⟨q,m,fun r k => ⟨_,w r k,fun x hx =>
    type_mono (fun _ hb => ⟨hb.1,hb.2.trans (g x hx)⟩ :
      proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)⟩⟩

theorem Route.pair {s : Route} {i δ : I} {u : Moore.Word}
    (h : Iteration.Ladder T) (l : Link T C) (k : Limit δ) (e : i < δ)
    (a : Holds p (fun x => Pass (C x) s.a s.b (s.ma.trans (s.ab.trans s.bc))
      (s.F.node i) (s.F.node δ) u)) :
    ∃ q ≤ p, ProperPair s.a s.b (s.ma.trans (s.ab.trans s.bc))
      (s.F.node i) (s.F.node δ) u T q := by
  obtain ⟨d,b,c,f⟩ := s.indices δ k
  obtain ⟨x,y,z⟩ := s.bounds i δ e
  obtain ⟨r,t,g⟩ := lock h p d (s.strict e)
  obtain ⟨v,w,j⟩ := lock_projection h r b x
  obtain ⟨m,n,o⟩ := lock_projection h v c y
  obtain ⟨q,bq,i'⟩ := lock_projection h m f z
  have ready : Mark.Ready (pins T q) s.a s.b (s.F.node i) (s.F.node δ) :=
    ⟨g _ (bq.trans (n.trans w)),j _ (bq.trans n),o _ bq,i' _ le_rfl⟩
  have pq := bq.trans (n.trans (w.trans t))
  refine ⟨q,pq,b.2,c.2,f.2,_,sound T q,ready,?_⟩
  have good : Holds q (fun _ => Pass (Mark.guess (pins T q)) s.a s.b
      (s.ma.trans (s.ab.trans s.bc)) (s.F.node i) (s.F.node δ) u) := by
    filter_upwards [a.down pq,pins_agree h l q d,pins_agree h l q b,pins_agree h l q c,pins_agree h l q f]
      with x pass ad ab ac af
    exact (Mark.stable ready _ ad ab ac af u).mp pass
  exact good.point.choose_spec.2

end
end Neutral.Random
