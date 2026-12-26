import Neutral.Frame
/-! Restricting a filtration to the order type of its union preserves
the rank computations, the bit tests, and the three ordinal parameters. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Set
noncomputable section
variable {a b c d k l : O} {f : d.ToType → c.ToType} {X Y : Set c.ToType}

def Match (f : d.ToType → c.ToType) (l k : O) : Prop :=
  ∀ x, x.toOrd.val < l ↔ (f x).toOrd.val < k

theorem whole (f : d.ToType → c.ToType) : Match f d c :=
  fun x => iff_of_true x.toOrd.property (f x).toOrd.property

theorem point (m : StrictMono f) (x : d.ToType) :
    Match f x.toOrd.val (f x).toOrd.val :=
  fun y => (show y.toOrd.val < x.toOrd.val ↔ y < x from ToType.mk.symm.lt_iff_lt).trans
    (m.lt_iff_lt.symm.trans ToType.mk.symm.lt_iff_lt.symm)

theorem Match.otp_eq (h : Match f l k) (m : StrictMono f) (s : X ⊆ range f) :
    otp (f ⁻¹' X) l = otp X k := by
  let g : proj (f ⁻¹' X) l → proj X k :=
    fun x => ⟨f x.val,x.property.1,(h _).mp x.property.2⟩
  have onto : Function.Surjective g := by
    rintro ⟨x,p,q⟩
    obtain ⟨y,rfl⟩ := s p
    exact ⟨⟨y,p,(h _).mpr q⟩,rfl⟩
  have inj : Function.Injective g := fun x y e => Subtype.ext (m.injective (congrArg Subtype.val e))
  exact type_eq.mpr ⟨⟨Equiv.ofBijective g ⟨inj,onto⟩,m.lt_iff_lt⟩⟩

theorem full_otp (h : k ≤ c) (u : ∀ i, up h i ∈ X) : otp X k = k := by
  rw [show otp X k = typeLT (proj X k) from rfl]
  refine Eq.trans ?_ (type_toType k)
  let g : k.ToType → proj X k :=
    fun i => ⟨_,u i,(up_val h i).trans_lt i.toOrd.property⟩
  have onto : Function.Surjective g := by
    rintro ⟨x,_,l⟩
    obtain ⟨y,rfl⟩ := up_onto h l
    exact ⟨y,rfl⟩
  have inj : Function.Injective g := fun _ _ e => (up_mono h).injective (congrArg Subtype.val e)
  exact (type_eq.mpr ⟨⟨Equiv.ofBijective g ⟨inj,onto⟩,(up_mono h).lt_iff_lt⟩⟩).symm

theorem fixed (m : StrictMono f) (h : ω₁ ≤ c) (u : ∀ i, up h i ∈ range f)
    {x : d.ToType} (l : (f x).toOrd.val ≤ ω₁) : x.toOrd.val = (f x).toOrd.val := by
  have e := (point m x).otp_eq m (Subset.refl (range f))
  rw [preimage_range] at e
  have w (i : (f x).toOrd.val.ToType) : up (l.trans h) i ∈ range f := by
    obtain ⟨j,p⟩ := up_onto h ((up_val (l.trans h) i).trans_lt (i.toOrd.property.trans_le l))
    rw [← p]
    exact u j
  exact (full_otp x.toOrd.property.le (fun _ => mem_univ _)).symm.trans
    (e.trans (full_otp (l.trans h) w))

theorem Match.images (h : Match f l k) (m : StrictMono f) (s : X ⊆ range f)
    (t : Y ⊆ range f) (C : LadderTable) (n : ℕ) :
    imageHeights C (f ⁻¹' X) (f ⁻¹' Y) l n = imageHeights C X Y k n := by
  ext r
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨x,⟨p,q⟩,e⟩
    rw [h.otp_eq m t,(point m x).otp_eq m t] at e
    exact ⟨f x,⟨p,(h _).mp q⟩,e⟩
  · rintro ⟨x,⟨p,q⟩,e⟩
    obtain ⟨y,rfl⟩ := s p
    exact ⟨y,⟨p,(h _).mpr q⟩,by rw [h.otp_eq m t,(point m y).otp_eq m t]; exact e⟩

theorem initial (m : StrictMono f) (h : ω₁ ≤ c) (u : ∀ i, up h i ∈ range f)
    (e : Match f ω₁ ω₁) (s : X ⊆ range f) (p : InitialMu X) :
    InitialMu (f ⁻¹' X) := by
  unfold InitialMu
  rw [e.otp_eq m s]
  refine ⟨p.1,fun x l => ?_⟩
  have z := (e x).mp l
  rw [fixed m h u z.le]
  exact p.2 _ z

theorem pass {v w : O} (m : StrictMono f) (e : Match f ω₁ ω₁)
    (p : Match f v a) (q : Match f w b) (s : X ⊆ range f) (t : Y ⊆ range f)
    (hc : ω₁ < c) (hd : ω₁ < d) (C : LadderTable) (r : Word) :
    Pass C v w hd (f ⁻¹' X) (f ⁻¹' Y) r ↔ Pass C a b hc X Y r := by
  simp only [Pass,Reading.oscillation,e.otp_eq m s,e.otp_eq m t,p.images m s t,q.images m s t,
    (whole f).images m s t]

theorem live_eq {v w : O} (m : StrictMono f) (e : Match f ω₁ ω₁)
    (p : Match f v a) (q : Match f w b) (t : Y ⊆ range f)
    (R : Request) (n : ℕ) :
    R.live v w (f ⁻¹' Y) n = R.live a b Y n := by
  simp only [Request.live,e.otp_eq m t,p.otp_eq m t,q.otp_eq m t,(whole f).otp_eq m t]

end
end Neutral.Compact
