import PaperII.HighSecondMaster

/-! # Ordinary covering and sparse reflection from the guarded masters

The auxiliary product drops out for dense sets decided by the prefix
alone. This gives the covering property and the internal responses needed
in the finite game. We use the original Moore ground-game construction
with the internality hypothesis localized below the sealed condition.
-/
namespace PaperII.HighSecond
open Moore Moore.Iteration Moore.Iteration.Skolem Moore.Traces Set
open scoped Classical
noncomputable section
universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i} {G : Geometry F}
  {C : AntichainChoice U} {S : Set (Tag A L U)}

open Skolem.Tag

/-- Local form of the countable hull property. -/
def Local (G : Geometry F) (C : AntichainChoice U) (S : Set (Tag A L U)) (p : Cond F R) :=
  1 ≤ i ∧ ∃ (h : Standard G C S) (g : Gate F U),
    ∀ q : Cond F R, q ≤ p → Settled g h.elementary i q.plan

theorem Local.down {p q : Cond F R} (h : Local G C S p) (le : q ≤ p) :
    Local G C S q := by
  obtain ⟨pos,s,g,u⟩ := h
  exact ⟨pos,s,g,fun r l => u r (l.trans le)⟩

theorem Local.reflect {p : Cond F R} (m : Local G C S p) (H : Sparse R (Tag A L U))
    (known : dense H.request ∈ S)
    (closed : ∀ r, plan r ∈ S → (H.possible r).Countable → H.possible r ⊆ S) :
    H.output p ⊆ S := by
  obtain ⟨pos,h,g,k⟩ := m
  obtain ⟨q,t,nq,_,_,d,⟨r,hr,rp,rq⟩⟩ := (k p le_rfl).apply pos H.request known H.dense (fun _ _ _ e => e)
  obtain ⟨v,rfl⟩ := R.cover hr
  exact fun x hx => closed q nq d ⟨v,rq,H.down (show v ≤ p from rp) hx⟩

theorem Local.kernel {p : Cond F R} (m : Local G C S p)
    (H : Kernel R U) (closed : Closed (Kernel.both H) S)
    (t : List (Tag A L U)) (ht : ∀ x ∈ t, x ∈ S) : (H t).output p ⊆ S := by
  obtain ⟨a,b⟩ := closed_union.mp closed
  refine m.reflect _ (a t ht rfl) ?_
  intro q nq cnt
  have e := b (plan q :: t) (by simp [nq]; exact ht)
  simpa only [Kernel.rules,dite_eq_left cnt] using e

theorem sparseOften (H : Sparse R (Tag A L U)) (G : Geometry F) (C : AntichainChoice U) :
    Often fun S => ∀ p : Cond F R, Local G C S p → H.output p ⊆ S := by
  refine ⟨Kernel.both (fun _ => H),?_⟩
  exact fun _ _ cl _ hp => hp.kernel (fun _ => H) cl [] (by simp)

theorem Base.cover (base : Base G i) (R : Presentation F i) :
    Relative.Cover (Cond F R) := by
  obtain ⟨pos,g,d,b⟩ := base
  obtain ⟨extra,step⟩ := b
  intro J inst D p total
  let Q := Cond F R
  let asks (j : J) (r : Plan A L) (_ : Unit) (x : Unit) :=
    ¬Compatible F i r p.plan ∨ ∃ q : Q, q.plan = r ∧ q ≤ p ∧ q ∈ D j
  obtain ⟨S,e⟩ := prepare G d extra i p.plan ∅ countable_empty asks factor
  obtain ⟨v,hv,l,_,m⟩ := step S e.std.count e.auxiliary e.std e.stage p.plan p.good e.known
  obtain ⟨s,rfl⟩ := R.cover hv
  refine ⟨s,l,?_⟩
  intro j
  let T := {r : Plan A L | plan r ∈ S ∧ ∃ q : Q, q.plan = r ∧ q ≤ p ∧ q ∈ D j}
  have cnt : T.Countable :=
    (e.std.count.preimage (f := plan) (by intro x y a; exact Tag.plan.inj a)).mono (fun _ h => h.1)
  choose pick eq _ mem using fun t : T => t.property.2
  refine ⟨range pick,@countable_range _ _ cnt.to_subtype _,by rintro _ ⟨t,rfl⟩; exact mem t,?_⟩
  intro q qs
  have dense' : Dense F i (fun r t => ∃ x, asks j r t x) := by
    intro r hr t
    by_cases h : Compatible F i r p.plan
    · obtain ⟨z,hz,hzr,hzp⟩ := h
      obtain ⟨u,rfl⟩ := R.cover hz
      obtain ⟨k,hk,y⟩ := total j u hzp
      exact ⟨k.plan,t,k.good,through_trans F R.persistent hk hzr,le_rfl,
        (),Or.inr ⟨k,rfl,hk.trans hzp,y⟩⟩
    exact ⟨r,t,hr,through_self F _ _,le_rfl,(),Or.inl h⟩
  obtain ⟨r,_,nr,_,_,⟨_,a⟩,⟨x,hx,xq,xr⟩⟩ :=
    (m _ q.good qs).apply pos _ (e.families j) dense' (fun _ _ _ e => e)
  obtain ⟨w,rfl⟩ := R.cover hx
  let t : T := ⟨r,nr,a.resolve_left fun no => no ⟨w.plan,w.good,xr,
    through_trans F R.persistent xq (through_trans F R.persistent qs l)⟩⟩
  exact ⟨pick t,⟨t,rfl⟩,w,xq,by change Through F i w.plan (pick t).plan; rw [eq]; exact xr⟩

open Moore.Game Moore.Reading Ordinal
variable {a b c : Game.O} (K : Cuts a b c)

theorem Base.protects (base : Base G i)
    (H : Finset c.ToType → Sparse R c.ToType) :
    Forced.Protects K (fun p t => (H t).output p) := by
  obtain ⟨pos,g,C,extra,steps⟩ := base
  intro Z cnt f j p
  let op := fun t : c.ToType × I => (⟨{mark F Unit (f t.1 t.2)},countable_singleton _⟩ :
    Outputs (Tag A L Unit))
  let rule := together extra (together (Kernel.both (sparseRule H Unit))
    (extend (testCode F Unit c) op))
  let seed := insert (mark F Unit j) (mark F Unit '' Z)
  obtain ⟨S,e⟩ := Skolem.prepare G C rule i p.plan seed ((cnt.image _).insert _)
    (fun (_ : Unit) _ _ (_ : Unit) => False) factor
  obtain ⟨more,both⟩ := closed_union.mp e.auxiliary
  obtain ⟨answers,cl⟩ := closed_union.mp both
  obtain ⟨q,hq,le,_,master⟩ := steps S e.std.count more e.std e.stage _ p.good e.known
  obtain ⟨r,rfl⟩ := R.cover hq
  obtain ⟨ν,lim,mem⟩ := e.std.trace
  let Y : Set c.ToType := mark F Unit ⁻¹' S
  have eq (k : I) : mark F Unit (up K.mu.le k) = mark F Unit k := by
    simp only [mark,up_val]
  refine ⟨r,le,ν,(mem j).mp (e.params (Or.inl rfl)),Y,
    fun x hx => e.params (Or.inr ⟨x,hx,rfl⟩),lim,?_,?_,?_⟩
  · ext k
    change mark F Unit (up K.mu.le k) ∈ S ↔ k < ν
    rw [eq,mem]
  · intro x hx k hk
    apply (mem _).mp
    apply extend_closed (test_inj F Unit c) cl (x,k) _ (mem_singleton _)
    simp [testCode,show mark F Unit x ∈ S from hx,(mem k).mpr hk]
  intro u hu t ht x hx
  have arg : ∀ y ∈ seqCode F Unit c t, y ∈ S := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact ht (by simpa using hz)
  have mp : Local G C S u := ⟨pos,e.std,g,fun v h => master _ v.good (h.trans hu)⟩
  have sub := mp.kernel (sparseRule H Unit) answers _ arg
  have ex : ∃ a, seqCode F Unit c a = seqCode F Unit c t := ⟨t,rfl⟩
  rw [sparseRule,dite_eq_left ex,seq_inj F Unit c ex.choose_spec] at sub
  exact sub (mem_image_of_mem _ hx)


end
end PaperII.HighSecond
