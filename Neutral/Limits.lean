import Neutral.Stack
/-! At limit stages all four projected order types are countable
nonzero limits. We use no regularity assumptions after compression. -/
namespace Neutral.Compact
open Moore Moore.Reading Moore.Game Ordinal Cardinal Set
noncomputable section
variable {a b c k : O} {K : Cuts a b c} {R : Request}

def ValidIndex (k : O) := k < ω₁ ∧ Order.IsSuccLimit k

theorem count_otp {X : Set c.ToType} (h : X.Countable) (k : O) : otp X k < ω₁ := by
  rw [← ord_aleph,lt_ord]
  have s : (proj X k).Countable := h.mono fun _ u => u.1
  change (type (α := ↥(proj X k)) LT.lt).card < ℵ₁
  rw [card_type]
  exact (mk_le_aleph0_iff.mpr s.to_subtype).trans_lt aleph0_lt_aleph_one

namespace Stack
variable (S : Stack R K)

theorem cut_mu {i j : I} (l : i < j) : CutBound (S.F i) (S.F j) ω₁ := by
  let x : I := ToType.mk ⟨otp (S.F i) ω₁,(S.shape i).initial.1⟩
  have e : (up K.mu.le x).toOrd.val = otp (S.F i) ω₁ :=
    (up_val K.mu.le x).trans (by simp [x,ToType.toOrd])
  have u := e.trans_lt (S.shape i).initial.1
  refine ⟨_,⟨((S.shape j).initial.2 _ u).mpr (e.trans_lt (S.strict _ _ l).height),u⟩,?_⟩
  intro y m
  rw [e]
  exact ((S.shape i).initial.2 _ m.2).mp m.1

theorem limit_index (bound : ∀ i j, i < j → CutBound (S.F i) (S.F j) k)
    (δ : I) (l : Limit δ) : ValidIndex (otp (S.F δ) k) := by
  obtain ⟨i,h⟩ := l.1
  obtain ⟨y,hy,_⟩ := bound i δ h
  have p := typein_lt_type LT.lt (⟨y,hy⟩ : proj (S.F δ) k)
  refine ⟨count_otp (S.shape δ).small _,Ordinal.isSuccLimit_iff.mpr
    ⟨(lt_of_le_of_lt zero_le p).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩⟩
  intro ξ v
  obtain ⟨x,rfl⟩ := typein_surj (α := ↥(proj (S.F δ) k)) LT.lt v
  obtain ⟨j,r,q⟩ := S.cont δ l _ x.property.1
  obtain ⟨z,u,b⟩ := bound j δ r
  let w : proj (S.F δ) k := ⟨z,u⟩
  have g : x < w := ToType.mk.symm.lt_iff_lt.mp (b _ ⟨q,x.property.2⟩)
  exact (Order.succ_le_of_lt ((typein_lt_typein LT.lt).mpr g)).trans_lt (typein_lt_type _ w)

theorem indices (δ : I) (l : Limit δ) :
    ValidIndex (otp (S.F δ) ω₁) ∧ ValidIndex (otp (S.F δ) a) ∧
    ValidIndex (otp (S.F δ) b) ∧ ValidIndex (otp (S.F δ) c) :=
  ⟨S.limit_index (fun _ _ h => S.cut_mu h) _ l,
    S.limit_index (fun i j h => (S.strict i j h).first) _ l,
    S.limit_index (fun i j h => (S.strict i j h).second) _ l,
    S.limit_index (fun i j h => (S.strict i j h).third) _ l⟩
end Stack
end
end Neutral.Compact
