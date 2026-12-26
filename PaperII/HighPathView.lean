import PaperII.HighPathSingleRow

/-!
# Pairs on the named chain, at the original indices

An increasing continuous enumeration is already supplied by the
chain constructor. No renumbering from the heights is needed.
-/
namespace PaperII.HighPath
open Moore Moore.Game Moore.Reading Continuum Set Cardinal
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
namespace NamedGame
open Neutral.Compact Ordinal
variable {P ι : Type} [Preorder P] {a b c : O} {K : Cuts a b c}
    {F : Field P c.ToType} {X Y : Set c.ToType} {p q : P} {ν : I}
    {s : Cuts.State a b c} {u : ℕ → Bool} {N : ℕ}

namespace Strand
open Neutral.Long
variable {d : Demand P K}
    {i j δ : I} {Z : Set c.ToType} {t r : P}

variable {A B : Rel P c} {x y : Path d}


open Moore.PsiBool hiding O rows lim ladder
open Sample (Align Valid)
variable {C : Iteration.Table P} {T : Menu.Book P} {n : ℕ}

namespace Chain
variable (U : Chain (Menu.demand K T))

abbrev Has (i : I) (p : P) (X : Set c.ToType) := ((U.node i).val X).atCond p

theorem mu_bound (e : U.Has i p X) (f : U.Has j p Y) (l : i < j) : CutBound X Y ω₁ := by
  let x := Check.index (otp X ω₁)
  have hi := (U.laws.shape e).initial.1
  have w : (Game.up K.mu.le x).toOrd.val = otp X ω₁ :=
    (up_val K.mu.le x).trans (Check.index_val hi)
  have z := w.trans_lt hi
  refine ⟨_,⟨((U.laws.shape f).initial.2 _ z).mpr
    (w.trans_lt (U.laws.strict e f l).height),z⟩,?_⟩
  intro y m
  rw [w]
  exact ((U.laws.shape e).initial.2 _ m.2).mp m.1

theorem cut {k : O} (l : Limit δ) (y : U.Has δ p Y)
    (h : ∀ q ≤ p, ∀ i < δ, ∀ X, U.Has i q X → CutBound X Y k) :
    ValidIndex (otp Y k) := by
  obtain ⟨i,b⟩ := l.1
  obtain ⟨q,v,X,x⟩ := U.laws.fill y i b
  obtain ⟨z,m,_⟩ := h q v i b X x
  have t := typein_lt_type LT.lt (⟨z,m⟩ : proj Y k)
  refine ⟨count_otp (U.laws.shape y).small _,Ordinal.isSuccLimit_iff.mpr
    ⟨(lt_of_le_of_lt zero_le t).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩⟩
  intro ξ f
  obtain ⟨w,rfl⟩ := typein_surj (α := ↥(proj Y k)) LT.lt f
  obtain ⟨t,u,j,g,Z,s,o⟩ := U.laws.cont y l _ w.property.1
  obtain ⟨z,m,e⟩ := h t u j g Z s
  let a : proj Y k := ⟨z,m⟩
  have d : w < a := ToType.mk.symm.lt_iff_lt.mp (e _ ⟨o,w.property.2⟩)
  exact (Order.succ_le_of_lt ((typein_lt_typein LT.lt).mpr d)).trans_lt
    (typein_lt_type _ a)

theorem valid (l : Limit δ) (y : U.Has δ p Y) : Sample.Valid K Y := by
  intro η r
  rcases r with rfl|rfl|rfl|r
  · exact U.cut l y fun _ g _ e _ x => U.mu_bound x (U.laws.down g y) e
  · exact U.cut l y fun _ g _ e _ x => (U.laws.strict x (U.laws.down g y) e).first
  · exact U.cut l y fun _ g _ e _ x => (U.laws.strict x (U.laws.down g y) e).second
  rw [mem_singleton_iff] at r
  rw [r]
  exact U.cut l y fun _ g _ e _ x => (U.laws.strict x (U.laws.down g y) e).third

def Serves (C : Iteration.Table P) :=
  ∀ {δ p Y}, Limit δ → U.Has δ p Y → ∃ q ≤ p, ∃ n, Align K T C Y q n

theorem ticket (s : U.Serves C) (h : Iteration.Ladder C) (l : Limit δ) (y : U.Has δ p Y) :
    ∃ q ≤ p, ∃ i < δ, ∀ r ≤ q, ∀ j < δ, i < j → ∀ X, U.Has j r X →
      ∃ v ≤ r, Sample.Ticket C K X Y v (Sample.letters T (Check.index (otp Y ω₁))) := by
  obtain ⟨q,g,n,b⟩ := s l y
  obtain ⟨r,m,i,u,f⟩ := U.laws.tail (U.laws.down g y) l n
  refine ⟨r,m.trans g,i,u,?_⟩
  intro t k j e o X x
  exact Sample.ticket h (U.valid l y)
    (U.laws.strict x (U.laws.down (k.trans (m.trans g)) y) e)
    (b.down (k.trans m)) (f t k j e o X x)

end Chain

end Strand
end NamedGame

end
end PaperII.HighPath
