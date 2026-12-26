import PaperII.CHFirstBound

/-! # Uniform marker choices at the three measurable cuts -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}
variable {a b : O}


structure Scale (P : Type) (a b c : O) where
  cuts : Cuts a b c
  level : Fin 3 → Cardinal.{0}
  eq : ∀ i, (level i).ord = coord a b c i
  inc : StrictMono level
  normal : ∀ i, Normal (level i)
  sm : ∀ i, #P < level i

abbrev PT (P : Type) (c : O) := Term P c.ToType c.ToType
abbrev ST (P : Type) (c : O) := Term P c.ToType Small

namespace Scale
variable (S : Scale P a b c) {i j : Fin 3}

theorem le (i) : (S.level i).ord ≤ c := by
  rw [S.eq]
  unfold coord
  split_ifs
  · exact S.cuts.a_le
  · exact S.cuts.b_le
  exact le_rfl

theorem sm' (i) : #Small < S.level i := small_lt (S.normal i).inaccessible

def op (i) (f : ST P c) (t : List Bool) :=
  (S.normal i).fix (S.le i) (S.sm i) (S.sm' i) f t

def rev (i) (f : PT P c) (t : List Bool) := (S.normal i).back (S.le i) f t

def floor (i j : Fin 3) := capAt (P := P) (S.le i) (coord a b c j)

def below (i : Fin 3) := capBelow (P := P) (S.le i)

structure Closed (F : Set (PT P c)) (G : Set (ST P c)) : Prop where
  op : ∀ i f, f ∈ G → ∀ t, S.op i f t ∈ G
  rev : ∀ i f, f ∈ F → ∀ t, S.rev i f t ∈ F
  floor : ∀ i j f, f ∈ F → ∀ t, S.floor i j f t ∈ F
  below : ∀ i f, f ∈ F → ∀ t, S.below i f t ∈ F

def high (i : Fin 3) (y : c.ToType) :=
  ∀ j, j < i → Tall (Index (S.level j) × P) c y.toOrd.val

structure Fresh (F : Set (PT P c)) (G : Set (ST P c)) (E : Set c.ToType)
    (i : Fin 3) (y : c.ToType) : Prop where
  cut : y.toOrd.val < coord a b c i
  high : S.high i y
  dominates : ∀ f ∈ F, ∀ l, Uses E l → ∀ p,
    (f l p).toOrd.val < coord a b c i → f l p < y
  labels : ∀ f ∈ G, ∀ t l, Uses E l → f (spread y t l) = S.op i f t l
  points : ∀ f ∈ F, ∀ t l, Uses E l → ∀ p,
    f (spread y t l) p < y → f (spread y t l) p = S.rev i f t l p

theorem aux_size (h : i < j) : #(Index (S.level i) × P) < S.level j := by
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_ord_toType]
  exact (mul_le_of_le (S.normal i).uncountable.le le_rfl (S.sm _).le).trans_lt (S.inc h)

theorem fresh {F : Set (PT P c)} {G : Set (ST P c)} {E : Set c.ToType}
    (f : F.Countable) (g : G.Countable) (e : E.Countable) (i : Fin 3) :
    ∃ y, S.Fresh F G E i y := by
  let m := S.normal i
  let h := S.le i
  have low : {η | S.high i (up h η)} ∈ m.U := by
    have d (j : Iio i) := tall_many m h (S.aux_size j.property)
    exact m.upward (m.diagonal (X := Iio i) inferInstance _ d)
      (fun _ q j l => mem_iInter.mp q ⟨j,l⟩)
  have labels := m.all_of g e (fun a t l η =>
    a (spread (up h η) t l) = S.op i a t l)
    (fun a _ t l => (m.same_fun (S.sm i) (S.sm' i)
      (fun η => a (spread (up h η) t l))).choose_spec)
  have points := m.all_of f e (fun a t l η => ∀ p, a (spread (up h η) t l) p < up h η →
    a (spread (up h η) t l) p = S.rev i a t l p) (fun a _ t l =>
      m.upward (m.complete (S.sm i) _ (fun p =>
        (m.end_point h (fun η => a (spread (up h η) t l) p)).choose_spec))
        fun _ k p => mem_iInter.mp k p)
  have dominate (x : c.ToType) :
      {η | x.toOrd.val < coord a b c i → x < up h η} ∈ m.U := by
    by_cases v : x.toOrd.val < coord a b c i
    · obtain ⟨k,rfl⟩ := up_onto h (v.trans_eq (S.eq _).symm)
      exact m.upward (m.tail k) fun _ t _ => up_mono _ t
    exact m.upward (Filter.univ_mem (f := m.U.toFilter)) fun _ _ t => (v t).elim
  have many := m.all_of f e (fun z _ l η => ∀ p,
    (z l p).toOrd.val < coord a b c i → z l p < up h η)
    (fun a _ _ l => m.upward (m.complete (S.sm i) _ (fun p => dominate (a l p)))
      (fun _ u p => mem_iInter.mp u p))
  obtain ⟨η,u,v,w,r⟩ := m.inhabited (m.meet low (m.meet many (m.meet labels points)))
  exact ⟨up h η,(up_val _ _).trans_lt (η.toOrd.property.trans_eq (S.eq i)),u,
    fun a k => v _ k [],w,r⟩

namespace Fresh
variable {S : Scale P a b c} {F : Set (PT P c)} {G : Set (ST P c)}
  {E : Set c.ToType} {y : c.ToType} (z : S.Fresh F G E i y)
include z

theorem mono {F' G' E'} (u : F' ⊆ F) (v : G' ⊆ G) (w : E' ⊆ E) :
    S.Fresh F' G' E' i y :=
  ⟨z.cut,z.high,fun _ k _ t => z.dominates _ (u k) _ (t.mono w),
    fun _ k _ _ t => z.labels _ (v k) _ _ (t.mono w),
    fun _ k _ _ t => z.points _ (u k) _ _ (t.mono w)⟩

theorem fix (c : S.Closed F G) (e : FixedOn G E) : FixedOn G (insert y E) :=
  e.add fun _ k t _ u => ⟨_,c.op i _ k t,z.labels _ k _ _ u⟩

variable [Preorder P]

theorem above (p : P) : ∀ x ∈ proj (Eval F E p) (coord a b c i), x < y := by
  rintro x ⟨⟨f,k,l,u,v⟩,d⟩
  rw [← v p le_rfl] at d ⊢
  exact z.dominates _ k _ u _ d

theorem endExtension (c : S.Closed F G) : Normal.End F E y := by
  rintro p x ⟨a,u,l,w,k⟩ g
  obtain ⟨t,r,b,rfl⟩ := split w
  exact ⟨_,c.rev i _ u t,r,b,fun q l =>
    (z.points _ u _ _ b q ((k q l).trans_lt g)).symm.trans (k q l)⟩

theorem top (cl : S.Closed F G) (p : P) (k : i < j) :
    Backs (Eval F E p) (Eval F (insert y E) p) (coord a b c j) := by
  obtain ⟨η,rfl⟩ := up_onto (S.le i) (z.cut.trans_eq (S.eq i).symm)
  have g : Tall (Index (S.level i) × P) c (coord a b c j) := by
    rw [← S.eq j]
    exact tall_cut (S.le j) ((S.aux_size k).trans_le ((S.normal j).regular.trans_eq
      (cof_toType _).symm))
  exact backs (S.le i) _ g (cl.floor i j) η p

theorem gap (cl : S.Closed F G) (p : P) {x} (m : x ∈ E) (k : i < j) (v : S.high j x) :
    Backs (Eval F E p) (Eval F (insert y E) p) x.toOrd.val := by
  obtain ⟨η,rfl⟩ := up_onto (S.le i) (z.cut.trans_eq (S.eq i).symm)
  exact backs_below (S.le i) x m (v _ k) (cl.below i) η p

end Fresh

end Scale

end
end PaperII.CHFirst
