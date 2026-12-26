import PaperII.CHFirstMarkers

/-! # Markers give the required space of protected gaps -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P X Y : Type} {c : O}
variable {a b : O}

variable [Preorder P]
    {F : Set (PT P c)} {G : Set (ST P c)} {E : Set c.ToType}
    {S : Scale P a b c}

def Basis (F : Set (PT P c)) := ∀ (A : Set c.ToType) p, A ⊆ Eval F A p

namespace Markers
variable (W : Markers S F G E) (cl : S.Closed F G) {z : Finset Ix} {i j : Fin 3} {x : Ix}

theorem pin_in (B : Basis F) (z : Finset Ix) (p : P) (i : Fin 3) :
    W.pin z i ⊆ proj (W.lower z p) (coord a b c i) := by
  intro y k
  exact ⟨W.into p i (B _ _ (W.pin_arg k)),W.pin_inside k⟩

def full (p : P) := ⋃ z, W.lower z p

theorem has (B : Basis F) (p : P) (x : Ix) : W.pt x ∈ W.full p :=
  mem_iUnion.mpr ⟨{x},B _ _ (Or.inr ⟨x,Finset.mem_singleton_self _,rfl⟩)⟩

include cl in
theorem higher (p : P) (z : Finset Ix) (i : Fin 3) {y}
    (m : y ∈ proj (W.full p) (coord a b c i)) :
    ∃ x, lane x = i ∧ (∀ w ∈ slice z i, w < x) ∧ y ≤ W.pt x := by
  obtain ⟨b,k⟩ := mem_iUnion.mp m.1
  obtain ⟨n,d⟩ := upper (z ∪ b) i
  have e : y ∈ W.lower (z ∪ b) p := W.lower_mono p Finset.subset_union_right k
  have l := (W.last d).above p y ⟨W.below_slice cl _ _ m.2 e,m.2⟩
  exact ⟨atLane i n,rfl,fun w h => d w (Finset.mem_filter.mpr
    ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mp h).1),sliced h⟩),l.le⟩

include cl in
theorem bounded (B : Basis F) (z : Finset Ix) (p : P) (i : Fin 3) :
    CutBound (W.lower z p) (W.full p) (coord a b c i) := by
  obtain ⟨n,d⟩ := upper z i
  refine ⟨_,⟨W.has B p (atLane i n),(W.fresh (atLane i n)).cut⟩,?_⟩
  intro x m
  exact ToType.mk.symm.strictMono ((W.last d).above p _ ⟨W.below_slice cl z p m.2 m.1,m.2⟩)

include cl in
theorem unchanged (p : P) (h : ∀ w ∈ slice z (lane x), w < x)
    {v} (k : v.toOrd.val < (W.pt x).toOrd.val) (m : v ∈ W.lower (insert x z) p) :
    v ∈ W.lower z p := by
  have t : slice (insert x z) (lane x) = insert x (slice z (lane x)) := by
    rw [slice,Finset.filter_insert,ite_eq_left le_rfl]
    rfl
  have a := W.below_slice cl _ _ (k.trans (W.fresh x).cut) m
  rw [t,lower,arg_insert] at a
  exact W.into p _ ((W.last h).endExtension cl _ _ a (ToType.mk.symm.lt_iff_lt.mp k))

include cl in
theorem preserved (p : P) (h : ∀ w ∈ slice z (lane x), w < x)
    (k : lane x ≠ j) :
    Backs (W.lower z p) (W.lower (insert x z) p) (coord a b c j) := by
  rcases lt_or_gt_of_ne k with l|l
  · have u := S.normal j
    have g : Tall (Index (S.level (lane x)) × P) c (coord a b c j) := by
      rw [← S.eq j]
      exact tall_cut (S.le j) ((S.aux_size l).trans_le (u.regular.trans_eq
        (cof_toType _).symm))
    have d := (W.fresh x).cut.trans_eq (S.eq _).symm
    obtain ⟨η,t⟩ := up_onto (S.le (lane x)) d
    rw [lower,lower,W.arg_insert,← t]
    exact backs _ _ g (cl.floor _ j) η _
  intro v m
  exact ⟨v,⟨W.unchanged cl p h (m.2.trans (W.high _ _ l)) m.1,m.2⟩,le_rfl⟩

include cl in
theorem saved (B : Basis F) (p : P) (h : ∀ w ∈ slice z (lane x), w < x)
    {v} (k : v ∈ W.pin z j) :
    Backs (W.lower z p) (W.lower (insert x z) p) v.toOrd.val := by
  rcases lt_trichotomy (lane x) j with l|l|l
  · have d := (W.fresh x).cut.trans_eq (S.eq _).symm
    obtain ⟨η,t⟩ := up_onto (S.le (lane x)) d
    have r : v ∈ W.args z := W.arg_mono (Finset.filter_subset ..) (W.pin_arg k)
    rw [lower,lower,W.arg_insert,← t]
    exact backs_below _ _ r (W.pin_high k _ l) (cl.below _) η p
  · subst j
    have r := (W.last h).above p _ ⟨B _ _ (W.pin_arg k),W.pin_inside k⟩
    intro t n
    exact ⟨t,⟨W.unchanged cl p h (n.2.trans (ToType.mk.symm.strictMono r)) n.1,n.2⟩,le_rfl⟩
  intro t n
  exact ⟨t,⟨W.unchanged cl p h (n.2.trans ((W.pin_inside k).trans (W.high _ _ l))) n.1,
    n.2⟩,le_rfl⟩

variable {U : Set (PT P c)} {L : Set (ST P c)} (V : Markers S U L E)

theorem subLower (h : F ⊆ U) (coh : W.pt = V.pt) (p : P) (z : Finset Ix) :
    W.lower z p ⊆ V.lower z p := by
  have eq : W.args z = V.args z := by simp only [args,coh]
  exact Eval.mono h eq.le

def space (cl : S.Closed F G) (B : Basis F)
    (cl' : S.Closed U L) (B' : Basis U) (h : F ⊆ U) (coh : W.pt = V.pt) (p : P) :
    Space a b (V.full p) (Finset Ix) where
  F z := W.lower z p
  pin := W.pin
  keep := fun _ _ l _ => image_mono (fun _ m => ⟨l m.1,m.2⟩)
  inF z := W.pin_in B z p
  sub z := (W.subLower V h coh p z).trans (subset_iUnion (fun v => V.lower v p) z)
  bounded z i := by
    obtain ⟨v,m,l⟩ := V.bounded cl' B' z p i
    exact ⟨v,m,fun x k => l x ⟨W.subLower V h coh p z k.1,k.2⟩⟩
  step := by
    intro z i y m
    obtain ⟨x,rfl,l,g⟩ := V.higher cl' p z i m
    refine ⟨insert x z,Finset.subset_insert ..,W.pt x,⟨x,⟨Finset.mem_insert_self ..,rfl⟩,rfl⟩,
      by rw [coh]; exact g,?_,?_,?_⟩
    · exact fun _ _ k => W.saved cl B p l k
    · exact fun _ k => W.preserved cl p l k
    exact fun _ k => W.unchanged cl p l k.2 k.1

theorem stamp (cl : S.Closed F G) (B : Basis F)
    (cl' : S.Closed U L) (B' : Basis U) (h : F ⊆ U) (coh : W.pt = V.pt)
    {D : LadderTable} {p : P} (g : GoodFour D a b (V.full p)) (z : Finset Ix) (n : ℕ)
    (w : ℕ → Bool) :
    ∃ u ≥ z, ∀ X ⊆ W.lower u p, W.pt '' (↑u : Set Ix) ⊆ X →
      height (D (otp (V.full p) ω₁)) (otp X ω₁) ≤ n → ACode.Pass D a b X (V.full p) w := by
  obtain ⟨u,l,t⟩ := (W.space V cl B cl' B' h coh p).stamp g z n w
  exact ⟨u,l,fun X s k => t X s (fun _ x m => by
    obtain ⟨j,t,rfl⟩ := m
    exact k ⟨j,t.1,rfl⟩)⟩


include cl in
theorem mu (p : P) (h : HasPoint (Eval F E p) ω₁) (z : Finset Ix) :
    proj (W.lower z p) ω₁ ⊆ proj (Eval F E p) ω₁ := by
  induction z using Finset.induction_on_max with
  | empty => simp [lower,arg_nil]
  | insert x z l k =>
    have t := W.last l
    obtain ⟨v,m,e⟩ := h
    have low : v.toOrd.val < coord a b c (lane x) := by
      rw [e]
      unfold coord
      split_ifs
      · exact S.cuts.low
      · exact S.cuts.low.trans S.cuts.ab
      exact S.cuts.mu
    have r : v < W.pt x := t.above p _ ⟨Eval.mono Subset.rfl subset_union_left m,low⟩
    intro y b
    have s : y < W.pt x := (ToType.mk.symm.lt_iff_lt.mp (b.2.trans_eq e.symm)).trans r
    apply k
    have u := b.1
    rw [lower,arg_insert] at u
    exact ⟨t.endExtension cl _ _ u s,b.2⟩

end Markers

end
end PaperII.CHFirst
