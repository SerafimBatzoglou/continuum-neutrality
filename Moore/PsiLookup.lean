import Moore.PsiConditions

/-!
# Deriving the four lookups and both bit orientations

The Boolean data explicitly read the fixed six-tuple addresses of
the supplied key. No independent correctness or rank witness for these
relations is needed. The positive and negative side tests use local
witnesses 0,1 or 1,0 after deciding one Boolean bit.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at inf_at)
open scoped Classical

variable {P : Type} [Preorder P]

local infixr:54 " ⟹ᵇ " => implies

theorem allO_at (a : O) (f : O → Value P) (p : P) :
    (allO a f).atCond p ↔ ∀ i : a.ToType, (f (grd _ i)).atCond p :=
  all_at _ _

theorem exO_at {a x : O} (h : x < a) {f : O → Value P} {p : P} (u : (f x).atCond p) :
    (exO a f).atCond p := by
  have hle := le_iSup (fun i : a.ToType => f (grd _ i)) (ToType.mk ⟨x,h⟩)
  apply hle
  simpa [grd,ToType.toOrd]

theorem natZero_at (p : P) : (natZero 0).atCond p :=
  (allO_at ..).mpr fun _ _ _ => not_lt.mpr bot_le

theorem natNext_at (p : P) (n : ℕ) : (natNext n ↑(n+1)).atCond p := by
  rw [Nat.cast_succ,← Order.succ_eq_add_one]
  refine ⟨Order.lt_succ _,(allO_at ..).mpr fun _ => (imp_at ..).mpr ?_⟩
  intro _ _ h _ _
  exact not_lt.mpr (Order.succ_le_iff.mpr h)

def oriented (g : Data P) : Value P :=
  allO ω fun n => exO ω fun i => exO ω fun j =>
    ((g 6 [n] ⟹ᵇ natZero j ⊓ natNext j i) ⊓
     ((g 6 [n])ᶜ ⟹ᵇ natZero i ⊓ natNext i j)) ⊓ (positive g n i ⊓ negative g n j)

theorem oriented_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.Path.sides = oriented g := rfl

theorem sides_oriented (g : Data P) : sides g ≤ oriented g := by
  intro p h
  apply (allO_at ..).mpr
  intro i
  let n := grd ω i
  have j := (allO_at ..).mp h i
  have z : (0 : O) < ω := by simp
  have o : (1 : O) < ω := by simp
  apply Value.regular
  intro q l
  obtain ⟨r,k,d|d⟩ := (g 6 [n]).casesAt q
  · refine ⟨r,k,exO_at o (exO_at z ⟨⟨?_,?_⟩,(imp_at ..).mp j.1 r (k.trans l) d⟩)⟩
    · exact (imp_at ..).mpr fun s _ _ => ⟨natZero_at s,by simpa using natNext_at s 0⟩
    · exact (imp_at ..).mpr fun s m e => (e s le_rfl (Value.down _ m d)).elim
  · refine ⟨r,k,exO_at z (exO_at o ⟨⟨?_,?_⟩,(imp_at ..).mp j.2 r (k.trans l) d⟩)⟩
    · exact (imp_at ..).mpr fun s m e => (d s m e).elim
    · exact (imp_at ..).mpr fun s _ _ => ⟨natZero_at s,by simpa using natNext_at s 0⟩

def readAt (K : Grid P) (a b c d e f : O) : Value P :=
  exO ω₁ fun r => liftGrid P (static 31) [a,b,c,d,e,f,r] ⊓ K [r]

/-- Supply the input relations, key, fixed arithmetic, fixed ranks and
the four automatically derived lookups. The remaining slots are exactly
the filtration and path witnesses (or unused). -/
def data (T W K : Grid P) (w : Data P) : Data P
  | 5 => T
  | 6 => W
  | 7 => K
  | 17 => liftGrid P (static 17)
  | 18 => liftGrid P (static 18)
  | 27 => fun xs => match xs with
    | [s] => readAt K 0 s 0 0 0 0
    | _ => ⊥
  | 28 => fun xs => match xs with
    | [s,t] => readAt K 1 s t 0 0 0
    | _ => ⊥
  | 29 => fun xs => match xs with
    | [s,n,d,x] => readAt K 2 s n d x 0
    | _ => ⊥
  | 30 => fun xs => match xs with
    | [s,n,d,x,y] => readAt K 3 s n d x y
    | _ => ⊥
  | 31 => liftGrid P (static 31)
  | i => w i

theorem data_static (T W K : Grid P) (w : Data P) (i : ℕ) (h : aux i) :
    data T W K w i = liftGrid P (static i) := by
  simp only [aux,decide_eq_true_eq] at h
  rcases h with rfl|rfl|rfl <;> rfl

theorem self_agree (x : Value P) (p : P) : (agree x x).atCond p :=
  ⟨(imp_at ..).mpr fun _ _ a => a,(imp_at ..).mpr fun _ _ a => a⟩

def link (g : Data P) (i j k l : O) : Value P :=
  let pos := fun a b c d e f => exO ω₁ fun r => g 31 [a,b,c,d,e,f,r] ⊓ g 7 [r]
  let dom := allO ω₁ fun s => agree (g 27 [s]) (pos i s i i i i)
  let ord := allO ω₁ fun s => allO ω₁ fun t => agree (g 28 [s,t]) (pos j s t i i i)
  let store := fun s n d => allO ω₁ fun x => agree (g 29 [s,n,d,x]) (pos k s n d x i)
  let edge := fun s n d => allO ω₁ fun x => allO ω₁ fun y =>
    agree (g 30 [s,n,d,x,y]) (pos l s n d x y)
  dom ⊓ (ord ⊓
    (allO ω₁ (fun s => allO ω fun n => store s n i ⊓ store s n j) ⊓
     allO ω₁ fun s => allO ω fun n => edge s n i ⊓ edge s n j))

def linked (g : Data P) : Value P :=
  exO ω fun i => natZero i ⊓ exO ω fun j => natNext i j ⊓
    exO ω fun k => natNext j k ⊓ exO ω fun l => natNext k l ⊓ link g i j k l

theorem linked_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.LookupCode.check = linked g := rfl

theorem linked_top (T W K : Grid P) (w : Data P) : linked (data T W K w) = ⊤ := by
  apply top_unique
  intro p _
  refine exO_at (show (0 : O) < ω by simp) ⟨natZero_at p,?_⟩
  refine exO_at (show (1 : O) < ω by simp) ⟨by simpa using natNext_at p 0,?_⟩
  refine exO_at (show (2 : O) < ω by simp) ⟨by simpa using natNext_at p 1,?_⟩
  refine exO_at (show (3 : O) < ω by simp) ⟨by simpa using natNext_at p 2,?_⟩
  refine ⟨(allO_at ..).mpr fun _ => self_agree _ _,(allO_at ..).mpr fun _ =>
    (allO_at ..).mpr fun _ => self_agree _ _,?_,?_⟩
  · exact (allO_at ..).mpr fun _ => (allO_at ..).mpr fun _ =>
      ⟨(allO_at ..).mpr fun _ => self_agree _ _, (allO_at ..).mpr fun _ => self_agree _ _⟩
  · exact (allO_at ..).mpr fun _ => (allO_at ..).mpr fun _ =>
      ⟨(allO_at ..).mpr fun _ => (allO_at ..).mpr fun _ => self_agree _ _,
       (allO_at ..).mpr fun _ => (allO_at ..).mpr fun _ => self_agree _ _⟩

open Continuum (Mu)

def mOrd (i : Mu) : O := grd ω₁ (Tuple.mu i)

theorem obj_mOrd (i : Mu) : obj (mOrd i) = Ranks.atM i :=
  obj_point ω₁ (omega_lt_omega.mpr one_lt_two) _

theorem readAt_rank (K : Grid P) (x : Tuple.Six) :
    readAt K (mOrd x.1) (mOrd x.2.1) (mOrd x.2.2.1) (mOrd x.2.2.2.1)
      (mOrd x.2.2.2.2.1) (mOrd x.2.2.2.2.2) = K [grd ω₁ (Tuple.rank x)] := by
  have rank (i : Mu) :
      liftGrid P (static 31) [mOrd x.1,mOrd x.2.1,mOrd x.2.2.1,mOrd x.2.2.2.1,
        mOrd x.2.2.2.2.1,mOrd x.2.2.2.2.2,mOrd i] =
        Value.const P (Tuple.block.rank x = i) := by
    simp only [liftGrid,List.map_cons,List.map_nil,obj_mOrd]
    exact congrArg (Value.const P) (propext (Ranks.unique Ranks.exists_graph.choose_spec x i))
  apply le_antisymm
  · apply iSup_le
    intro y
    obtain ⟨i,rfl⟩ := Tuple.mu.surjective y
    intro p h
    have e := h.1
    change (liftGrid P (static 31) [_,_,_,_,_,_,mOrd i]).atCond p at e
    rw [rank] at e
    have hi : Tuple.block.rank x = i := e
    subst i
    exact h.2
  · intro p h
    apply exO_at (Tuple.rank x).toOrd.property
    refine ⟨?_,h⟩
    exact (rank (Tuple.block.rank x)).symm ▸
      (show (Value.const P (Tuple.block.rank x = Tuple.block.rank x)).atCond p from rfl)

theorem mOrd_nat (n : ℕ) : mOrd (Tuple.nat n) = n := by
  unfold mOrd grd
  rw [Ranks.mu_ord]
  simp [Tuple.nat,Continuum.Packing.nat]

theorem mOrd_level (i : Branches.Level) : mOrd (Tuple.mu.symm i) = grd ω₁ i := by
  simp [mOrd]

theorem mOrd_bit (d : Bool) : mOrd (Tuple.bit d) = d.toNat := by
  cases d
  · exact mOrd_nat 0
  · exact mOrd_nat 1

/-- All four lookups on their intended argument domains directly
read the rank of the corresponding field from the Boolean key. -/
theorem field_values (T W K : Grid P) (w : Data P) (s t x y : Branches.Level)
    (n : ℕ) (d : Bool) :
    let g := data T W K w
    g 27 [grd ω₁ s] = K [grd ω₁ (Tuple.tables.domain s)] ∧
    g 28 [grd ω₁ s,grd ω₁ t] = K [grd ω₁ (Tuple.tables.order s t)] ∧
    g 29 [grd ω₁ s,n,d.toNat,grd ω₁ x] = K [grd ω₁ (Tuple.tables.stored s n d x)] ∧
    g 30 [grd ω₁ s,n,d.toNat,grd ω₁ x,grd ω₁ y] = K [grd ω₁ (Tuple.tables.edge s n d x y)] := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Tuple.fields,mOrd_nat,mOrd_level,Nat.cast_zero] using!
      readAt_rank K (Tuple.fields (.domain s))
  · simpa only [Tuple.fields,mOrd_nat,mOrd_level,Nat.cast_zero,Nat.cast_one] using!
      readAt_rank K (Tuple.fields (.order s t))
  · simpa only [Tuple.fields,mOrd_nat,mOrd_level,mOrd_bit,Nat.cast_zero,Nat.cast_ofNat] using!
      readAt_rank K (Tuple.fields (.stored s n d x))
  · simpa only [Tuple.fields,mOrd_nat,mOrd_level,mOrd_bit,Nat.cast_ofNat] using!
      readAt_rank K (Tuple.fields (.edge s n d x y))


end
end Moore.PsiBool
