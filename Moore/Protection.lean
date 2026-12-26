import Moore.Sparse

/-!
# Prefix protection for arbitrary sparse ground requests

For one finite set of ordinals at a time, reflect all possible answers
below the master of a countable hull. This supplies the diagonal payoff
for the forced finite game.
-/
namespace Moore.Iteration.Skolem
open Moore.Traces Moore.Game Moore.Reading Set Ordinal Tag Cardinal
open scoped Classical
noncomputable section

universe u v w z
variable {A : Type u} {L : Type v} {W : Type w} {B : Type z}
  [PartialOrder B] [OrderTop B] {U : Type} [Preorder U]
  {F : Language A L W B} {i : Traces.O} {R : Presentation F i}

variable {X T : Type*}

/-- Extend an operation from coded lists by using the empty output elsewhere. -/
def extend (code : X → List T) (H : X → Outputs T) : Rule T :=
  fun l => if h : ∃ x, code x = l then H h.choose else ⟨∅,countable_empty⟩

theorem extend_closed {code : X → List T} (inj : Function.Injective code)
    {H : X → Outputs T} {S : Set T} (h : Closed (extend code H) S)
    (x : X) (hx : ∀ t ∈ code x, t ∈ S) : (H x).val ⊆ S := by
  have ex : ∃ y, code y = code x := ⟨x,rfl⟩
  have a := h (code x) hx
  rwa [extend,dite_eq_left ex,inj ex.choose_spec] at a

variable {a b c : Game.O} (K : Cuts a b c)

def mark (F : Language A L W B) (U : Type) {k : Game.O} (x : k.ToType) : Tag A L U :=
  raw (F.obj x.toOrd.val)

theorem mark_inj (F : Language A L W B) (U : Type) (k : Game.O) :
    Function.Injective (mark F U (k := k)) :=
  fun _ _ e => ToType.mk.symm.injective (Subtype.ext (F.ord_inj (Tag.raw.inj e)))

def testCode (F : Language A L W B) (U : Type) (c : Game.O) (x : c.ToType × I) :=
  [mark F U x.1,mark F U x.2]

theorem test_inj (F : Language A L W B) (U : Type) (c : Game.O) :
    Function.Injective (testCode F U c) := by
  intro x y e
  simp only [testCode,List.cons.injEq] at e
  exact Prod.ext (mark_inj F U _ e.1) (mark_inj F U _ e.2.1)

def seqCode (F : Language A L W B) (U : Type) (c : Game.O) (s : Finset c.ToType) :=
  s.toList.map (mark F U)

theorem seq_inj (F : Language A L W B) (U : Type) (c : Game.O) :
    Function.Injective (seqCode F U c) := by
  intro s t e
  have l := List.map_injective_iff.mpr (mark_inj F U c) e
  ext x
  simpa using (show x ∈ s.toList ↔ x ∈ t.toList by rw [l])

def Sparse.image (h : Sparse R X) (f : X → T) : Sparse R T where
  output p := f '' h.output p
  down le := image_mono (h.down le)
  localCount p := by
    obtain ⟨q,le,cnt⟩ := h.localCount p
    refine ⟨q,le,(cnt.image f).mono ?_⟩
    rintro _ ⟨r,hr,x,hx,rfl⟩
    exact ⟨x,⟨r,hr,hx⟩,rfl⟩

def sparseRule (H : Finset c.ToType → Sparse R c.ToType) (U : Type) : Kernel R U :=
  fun l => if h : ∃ t, seqCode F U c t = l then (H h.choose).image (mark F U)
    else ⟨fun _ => ∅,fun _ => Subset.rfl,fun p => ⟨p,le_rfl,by simp⟩⟩

theorem Standard.trace {S : Set (Tag A L U)} {G : Geometry F} {C : AntichainChoice U}
    (h : Standard G C S) :
    ∃ ν : I, Limit ν ∧ ∀ j : I, mark F U j ∈ S ↔ j < ν := by
  let ν : I := ToType.mk ⟨F.height (objects S),(G.height_small h.small).trans_eq (ord_aleph 1)⟩
  have eq : ν.toOrd.val = F.height (objects S) := by simp [ν,ToType.toOrd]
  have mem (j : I) : mark F U j ∈ S ↔ j < ν := by
    rw [← ToType.mk.symm.lt_iff_lt]
    change F.obj j.toOrd.val ∈ objects S ↔ j.toOrd.val < ν.toOrd.val
    rw [eq]
    exact h.initial (j.toOrd.property.trans_eq (ord_aleph 1).symm)
  refine ⟨ν,⟨?_,?_⟩,mem⟩
  · let j : I := ToType.mk ⟨0,h.height_limit.bot_lt.trans (G.height_small h.small)
      |>.trans_eq (ord_aleph 1)⟩
    refine ⟨j,(mem j).mp ?_⟩
    simpa [j,mark,ToType.toOrd] using (show raw (F.obj 0) ∈ S from h.zero)
  intro j hj
  have lt : j.toOrd.val < F.height (objects S) :=
    (show j.toOrd.val < ν.toOrd.val from ToType.mk.symm.strictMono hj).trans_eq eq
  have ls := h.height_limit.succ_lt lt
  let k : I := ToType.mk ⟨_,(ls.trans (G.height_small h.small)).trans_eq (ord_aleph 1)⟩
  have e : k.toOrd.val = Order.succ j.toOrd.val := by simp [k,ToType.toOrd]
  exact ⟨k,ToType.mk.symm.lt_iff_lt.mp (show j.toOrd.val < k.toOrd.val by
    rw [e]; exact Order.lt_succ _),ToType.mk.symm.lt_iff_lt.mp
    (show k.toOrd.val < ν.toOrd.val by rw [eq,e]; exact ls)⟩

variable {G : Geometry F} {C : AntichainChoice Unit} {extra : Rule (Tag A L Unit)}

theorem protects (steps : Successors G C extra i)
    (H : Finset c.ToType → Sparse R c.ToType) :
    Forced.Protects K (fun p t => (H t).output p) := by
  intro Z cnt f j p
  let op := fun t : c.ToType × I => (⟨{mark F Unit (f t.1 t.2)},countable_singleton _⟩ :
    Outputs (Tag A L Unit))
  let rule := together extra (together (Kernel.both (sparseRule H Unit))
    (extend (testCode F Unit c) op))
  let seed := insert (mark F Unit j) (mark F Unit '' Z)
  obtain ⟨S,e⟩ := prepare G C rule i p.plan seed ((cnt.image _).insert _)
    (fun (_ : Unit) _ _ (_ : Unit) => False) factor
  obtain ⟨more,both⟩ := closed_union.mp e.auxiliary
  obtain ⟨answers,cl⟩ := closed_union.mp both
  have master := e.std.iterate R.persistent (fun _ _ => (Set.toFinite _).countable)
    i e.stage (steps S e.std more e.stage)
  obtain ⟨q,hq,le,mq,_⟩ := add_master F R.persistent e.std.model e.std.small
    (fun _ _ => e.std.shape) p.good (e.std.internal p.good e.known)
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
  have mp := contains_mono F (show Through F i u.plan r.plan from hu) mq
  have sub := Kernel.reflects (sparseRule H Unit) e.std answers master () mp _ arg
  have ex : ∃ a, seqCode F Unit c a = seqCode F Unit c t := ⟨t,rfl⟩
  rw [sparseRule,dite_eq_left ex,seq_inj F Unit c ex.choose_spec] at sub
  exact sub (mem_image_of_mem _ hx)

theorem start_from_masters (steps : Successors G C extra i)
    (H : Finset c.ToType → Sparse R c.ToType) {κ : Cardinal.{0}}
    (cc : Continuum.ChainCondition κ (Cond F R)) (sm : κ ≤ Order.cof a.ToType) :
    Forced.Starts K (fun p t => (H t).output p) :=
  Forced.starts K _ cc sm (protects K steps H)

end
end Moore.Iteration.Skolem
