import Neutral.Limits
import Neutral.Relabel
/-! The collapsed address has size at most aleph one, and the compact
tests are preserved including their local order type indices. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Cardinal Set
noncomputable section
variable {a b c d : O} {K : Cuts a b c} {R : Request}

structure Solution (R : Request) (a b c : O) where
  ma : ω₁ < a
  ab : a < b
  bc : b < c
  small : c < ω_ 2
  chain : Chain c.ToType
  initial : ∀ i, InitialMu (chain.node i)
  strict : StrictMono (fun i => otp (chain.node i) ω₁)
  indices : ∀ δ, Limit δ → ValidIndex (otp (chain.node δ) ω₁) ∧ ValidIndex (otp (chain.node δ) a) ∧
    ValidIndex (otp (chain.node δ) b) ∧ ValidIndex (otp (chain.node δ) c)
  bounds : ∀ i j, i < j → CutBound (chain.node i) (chain.node j) a ∧
    CutBound (chain.node i) (chain.node j) b ∧ CutBound (chain.node i) (chain.node j) c
  above : ∀ δ, Limit δ → ∀ n, ∃ t < δ, ∀ j < δ, t < j →
    ∀ i ∈ R.live a b (chain.node δ) n,
      Pass (R.D i) a b (ma.trans (ab.trans bc)) (chain.node j) (chain.node δ) (R.word (otp (chain.node δ) ω₁))

namespace Stack
variable (S : Stack R K)

theorem embedding : ∃ d : O, d < ω_ 2 ∧ ∃ f : d.ToType → c.ToType,
    StrictMono f ∧ range f = S.carrier := by
  let d := typeLT ↥S.carrier
  have h : d < ω_ 2 := by
    rw [← ord_aleph,lt_ord]
    have e : d.card = #S.carrier := card_type _
    rw [e]
    exact S.small.trans_lt (aleph_lt_aleph.mpr (one_lt_two : (1 : O) < 2))
  obtain ⟨w⟩ := type_eq.mp (type_toType d)
  let u : d.ToType ≃o S.carrier := OrderIso.ofRelIsoLT w
  refine ⟨d,h,fun x => (u x).val,fun _ _ l => u.strictMono l,?_⟩
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact (u y).property,fun g =>
    ⟨u.symm ⟨x,g⟩,congrArg Subtype.val (u.apply_symm_apply _)⟩⟩

theorem compress (ma : ω₁ < a) (ab : a < b) (bc : b < c)
    (full : ∀ x : c.ToType, x.toOrd.val ≤ ω₁ ∨ x.toOrd.val = a ∨ x.toOrd.val = b →
      x ∈ S.carrier) :
    ∃ v w d, Nonempty (Solution R v w d) := by
  obtain ⟨d,h,f,m,e⟩ := S.embedding
  have all (i : I) : up K.mu.le i ∈ range f := by
    rw [e]
    exact full _ (.inl ((up_val K.mu.le i).trans_lt i.toOrd.property).le)
  have atPoint (k : O) (l : k < c) (u : k ≤ ω₁ ∨ k = a ∨ k = b) :
      ∃ x, (f x).toOrd.val = k := by
    let y : c.ToType := ToType.mk ⟨k,l⟩
    have z : y.toOrd.val = k := by simp [y,ToType.toOrd]
    obtain ⟨x,kx⟩ := (show y ∈ range f by rw [e]; exact full _ (by rw [z]; exact u))
    exact ⟨x,by rw [kx,z]⟩
  obtain ⟨z,hz⟩ := atPoint _ K.mu (.inl le_rfl)
  obtain ⟨v,hv⟩ := atPoint _ (ab.trans bc) (.inr (.inl rfl))
  obtain ⟨w,hw⟩ := atPoint _ bc (.inr (.inr rfl))
  have ez := (fixed m K.mu.le all hz.le).trans hz
  have hm := point m z
  rw [hz,ez] at hm
  have ha := point m v
  rw [hv] at ha
  have hb := point m w
  rw [hw] at hb
  have l : ω₁ < v.toOrd.val := ez ▸ (ha z).mpr (by rw [hz]; exact ma)
  have o : v.toOrd.val < w.toOrd.val := (hb v).mpr (by rw [hv]; exact ab)
  have sub (i) : S.F i ⊆ range f := by rw [e]; exact subset_iUnion S.F i
  have small (i) := (S.shape i).small.preimage m.injective
  let F : Chain d.ToType :=
    { node := fun i => f ⁻¹' S.F i
      mono := fun _ _ t => preimage_mono (S.mono t)
      count := small
      cover := by
        intro x
        have hy : f x ∈ S.carrier := by rw [← e]; exact mem_range_self x
        obtain ⟨i,l⟩ := mem_iUnion.mp hy
        exact ⟨i,l⟩
      cont := fun δ g x y => S.cont δ g (f x) y }
  refine ⟨v.toOrd.val,w.toOrd.val,d,⟨l,o,w.toOrd.property,h,F,
    fun i => Compact.initial m K.mu.le all hm (sub i) (S.shape i).initial,?_,?_,?_,?_⟩⟩
  · intro i j r
    change otp (f ⁻¹' S.F i) ω₁ < otp (f ⁻¹' S.F j) ω₁
    rw [hm.otp_eq m (sub i),hm.otp_eq m (sub j)]
    exact (S.strict i j r).height
  · intro δ g
    simp only [F,hm.otp_eq m (sub δ),ha.otp_eq m (sub δ),hb.otp_eq m (sub δ),(whole f).otp_eq m (sub δ)]
    exact S.indices δ g
  · intro i j ij
    have cut {l k : O} (h : Match f l k) (b : CutBound (S.F i) (S.F j) k) :
        CutBound (F.node i) (F.node j) l := by
      obtain ⟨y,hy,g⟩ := b
      obtain ⟨x,rfl⟩ := sub j hy.1
      refine ⟨x,⟨hy.1,(h _).mpr hy.2⟩,?_⟩
      intro z hz
      exact ToType.mk.symm.lt_iff_lt.mpr (m.lt_iff_lt.mp
        (ToType.mk.symm.lt_iff_lt.mp (g (f z) ⟨hz.1,(h _).mp hz.2⟩)))
    have t := S.strict i j ij
    exact ⟨cut ha t.first,cut hb t.second,cut (whole f) t.third⟩
  · intro δ g n
    obtain ⟨t,k,r⟩ := S.tail δ g n
    refine ⟨t,k,fun j u p i hi => ?_⟩
    have eq : otp (F.node δ) ω₁ = otp (S.F δ) ω₁ := hm.otp_eq m (sub δ)
    rw [eq]
    exact (pass m hm ha hb (sub j) (sub δ) K.mu _ _ _).mpr
      (r j u p i ((live_eq m hm ha hb (sub δ) R n) ▸ hi))
end Stack

theorem cuts : ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ Cuts a b c := by
  let u := Order.succ (ℵ₁ : Cardinal.{0})
  let v := Order.succ u
  let w := Order.succ v
  have hi : ℵ₁ < u := Order.lt_succ _
  have hj : u < v := Order.lt_succ _
  have hk : v < w := Order.lt_succ _
  have i : ω₁ < u.ord := by rw [← ord_aleph]; exact ord_lt_ord.mpr hi
  have j := ord_lt_ord.mpr hj
  have k := ord_lt_ord.mpr hk
  refine ⟨u.ord,v.ord,w.ord,i,j,k,i.trans (j.trans k),(j.trans k).le,k.le,?_,?_,?_⟩
  · rw [cof_toType,(isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
    exact hi
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans hi).le).cof_ord]
    exact hj
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans (hi.trans hj)).le).cof_ord]
    exact hk

def Solves := ∀ R : Request, ∃ a b c, Nonempty (Solution R a b c)

theorem solve (h : PhiTree.PFA) (R : Request) : ∃ v w d, Nonempty (Solution R v w d) := by
  obtain ⟨a,b,c,ma,ab,bc,K⟩ := cuts
  let z : c.ToType := ToType.mk ⟨ω₁,K.mu⟩
  let x : c.ToType := ToType.mk ⟨a,ab.trans bc⟩
  let y : c.ToType := ToType.mk ⟨b,bc⟩
  obtain ⟨S,u,e⟩ := Stack.from_pfa R K h
    (show ({z,x,y} : Set c.ToType).Countable by simp)
  apply S.compress ma ab bc
  intro t l
  have eq (p : c.ToType) (r : t.toOrd.val = p.toOrd.val) : t = p :=
    ToType.mk.symm.injective (Subtype.ext r)
  rcases l with l|l|l
  · obtain rfl'|low := eq_or_lt_of_le l
    · exact u (.inl (eq z (by simp [z,ToType.toOrd] at *; exact rfl')))
    obtain ⟨i,rfl⟩ := up_onto K.mu.le low
    exact e i
  · exact u (.inr (.inl (eq x (by simpa [x,ToType.toOrd] using l))))
  · exact u (.inr (.inr (eq y (by simpa [y,ToType.toOrd] using l))))

end
end Neutral.Compact
