import PaperII.CHFirstCritical

/-! # Bounds preserved when a lower measurable is used

For a higher coordinate one needs bounds below earlier markers as
well as below the cardinal itself. The latter are fixed parameters
of the presentation. The former are passed as one more argument.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}

variable {κ μ : Cardinal.{0}} (m : Normal κ) {E : Set c.ToType}

def Tall (J : Type) (c k : O) :=
  ∀ f : J → c.ToType, ∃ b : c.ToType, b.toOrd.val < k ∧
    ∀ j, (f j).toOrd.val < k → f j < b

theorem tall_cut (h : μ.ord ≤ c) (l : #X < Order.cof (Index μ)) : Tall X c μ.ord := by
  intro f
  let g (j : X) : Index μ := if u : (f j).toOrd.val < μ.ord then ToType.mk ⟨_,u⟩
    else ToType.mk ⟨0,ord_pos.mpr (lt_of_le_of_lt zero_le (l.trans_le
      ((Game.cof_bound _).trans (mk_ord_toType _).le)))⟩
  obtain ⟨b,w⟩ := Game.strict_bound l g
  refine ⟨up h b,(up_val _ _).trans_lt b.toOrd.property,?_⟩
  intro j d
  have t : up h (g j) = f j := by
    apply ToType.mk.symm.injective
    apply Subtype.ext
    exact (up_val _ _).trans (by simp [g,d,ToType.toOrd])
  exact t.symm.trans_lt (up_mono _ (w _))

theorem tall_many (h : κ.ord ≤ c) (l : #X < κ) :
    {η : Index κ | Tall X c (up h η).toOrd.val} ∈ m.U := by
  apply m.upward (m.high l)
  intro η u f
  let g (j : X) : Index κ := if v : (f j).toOrd.val < κ.ord then ToType.mk ⟨_,v⟩ else η
  obtain ⟨b,y,s⟩ := u g
  refine ⟨up h b,ToType.mk.symm.strictMono (up_mono _ y),?_⟩
  intro j d
  have t : up h (g j) = f j := by
    apply ToType.mk.symm.injective
    apply Subtype.ext
    exact (up_val _ _).trans (by
      simp [g,(d.trans_eq (up_val _ _)).trans η.toOrd.property,ToType.toOrd])
  have a : g j < η := (up_mono _).lt_iff_lt.mp (t.trans_lt (ToType.mk.symm.lt_iff_lt.mp d))
  exact t.symm.trans_lt (up_mono _ (s _ a))

def ceiling (k : O) (d : c.ToType) (f : X → c.ToType) : c.ToType :=
  if h : Tall X c k then (h f).choose else d

theorem ceiling_spec {k : O} (h : Tall X c k) (d : c.ToType) (f : X → c.ToType) :
    (ceiling k d f).toOrd.val < k ∧ ∀ j, (f j).toOrd.val < k → f j < ceiling k d f := by
  rw [ceiling,dite_eq_left h]
  exact (h f).choose_spec

variable (h : κ.ord ≤ c) {F : Set (Term P c.ToType c.ToType)}

def capAt (k : O) (f : Term P c.ToType c.ToType) (t : List Bool) :
    Term P c.ToType c.ToType :=
  fun l p => ceiling k (f l p)
    (fun w : Index κ × P => f (spread (up h w.1) t l) w.2)

def capBelow (f : Term P c.ToType c.ToType) (t : List Bool) :
    Term P c.ToType c.ToType
  | [],p => f [] p
  | x :: l,p => capAt h x.toOrd.val f t l p

variable [Preorder P]

theorem backs (k : O) (g : Tall (Index κ × P) c k)
    (cl : ∀ a ∈ F, ∀ t, capAt h k a t ∈ F) (η : Index κ) (p : P) :
    Backs (Eval F E p) (Eval F (insert (up h η) E) p) k := by
  rintro x ⟨⟨a,u,l,w,v⟩,d⟩
  obtain ⟨t,b,o,rfl⟩ := split w
  let f (y : Index κ × P) := a (spread (up h y.1) t b) y.2
  obtain ⟨m,k⟩ := ceiling_spec g (a b p) f
  exact ⟨_,⟨⟨_,cl a u t,b,o,fun q _ => by
    dsimp only [capAt,ceiling,f]
    rw [dite_eq_left g,dite_eq_left g]⟩,m⟩,
    ((v p le_rfl).symm.trans_lt (k (η,p) (by simpa [f,v p le_rfl] using d))).le⟩

theorem backs_below (x : c.ToType) (hx : x ∈ E)
    (g : Tall (Index κ × P) c x.toOrd.val)
    (cl : ∀ a ∈ F, ∀ t, capBelow h a t ∈ F) (η : Index κ) (p : P) :
    Backs (Eval F E p) (Eval F (insert (up h η) E) p) x.toOrd.val := by
  rintro y ⟨⟨a,u,l,w,v⟩,d⟩
  obtain ⟨t,b,o,rfl⟩ := split w
  let f (y : Index κ × P) := a (spread (up h y.1) t b) y.2
  obtain ⟨m,k⟩ := ceiling_spec g (a b p) f
  refine ⟨_,⟨⟨_,cl a u t,x :: b,?_,?_⟩,m⟩,
    ((v p le_rfl).symm.trans_lt (k (η,p) (by simpa [f,v p le_rfl] using d))).le⟩
  · intro i h
    exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ hx) (o _)
  intro q _
  dsimp only [capBelow,capAt,ceiling,f]
  rw [dite_eq_left g,dite_eq_left g]

end
end PaperII.CHFirst
