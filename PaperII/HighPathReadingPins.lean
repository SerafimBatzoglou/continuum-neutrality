import PaperII.HighPathSample

/-!
# Finite pins, including the dependent word bits

All pins come from a single condition below a positive trial. They
certify every scan required for this pair and also decide the finite
prefix of the target word. Neither the word nor the ladders need have
a global ground value.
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

open Moore.PsiBool hiding O rows lim ladder
open Moore.Branches Filter
open Continuum.Value (some_at)
open Neutral.Long
variable {C : Moore.Iteration.Table P}

namespace Sample
open Menu (rows lower Raw)
variable {T : Menu.Book P} {η ξ : O} {n m k : ℕ} {i : I}

def pins (C : Iteration.Table P) (p : P) : Mark :=
  fun η k x => ∃ i, PsiBool.point i = x ∧ (C (idx η,k,i)).atCond p

theorem sound (C : Iteration.Table P) (p : P) : SoundMark C p (pins C p) := by
  rintro η h _ k _ ⟨i,rfl,v⟩
  exact ⟨i,rfl,by rwa [index h] at v⟩

namespace Data
variable (d : Data T C K Y p)

theorem agrees (h : Iteration.Ladder C) (v : Valid K Y) (r : η ∈ rows K Y) (n : ℕ) :
    Mark.Agrees (pins C (d.seq.point n)) (Menu.ladder d.raw) η := by
  rintro k _ ⟨i,rfl,x⟩
  obtain ⟨j,b,u⟩ := ((d.val η r k).and (eventually_ge_atTop n)).exists
  rw [d.exact_val,(h _ (limit_idx (v _ r)) _).2.1 _ _ _ b (Value.down _ (d.seq.down u) x)]

theorem locks (h : Iteration.Ladder C) (v : Valid K Y) (r : η ∈ rows K Y) (l : ξ < η) :
    ∀ᶠ j in atTop, Mark.Locked (pins C (d.seq.point j)) η ξ := by
  obtain ⟨k,s⟩ := (d.ladder h v r).2.2 _ l
  have all : ∀ᶠ j in atTop, ∀ i ≤ k, ∃ x, pins C (d.seq.point j) η i x := by
    apply (finite_Iic k).eventually_all.mpr
    intro i _
    filter_upwards [d.val η r i] with j u
    exact ⟨_,_,rfl,u⟩
  filter_upwards [all] with j g
  have live := g k le_rfl
  refine ⟨k,?_,g⟩
  rw [Mark.guess,dite_eq_left live]
  exact s.trans_eq (d.agrees h v r j _ _ live.choose_spec)

theorem cut (h : Iteration.Ladder C) (v : Valid K Y) {f : O}
    (r : otp Y f ∈ rows K Y) (l : CutBound X Y f) :
    ∀ᶠ j in atTop, Mark.Locks (pins C (d.seq.point j)) X Y f := by
  obtain ⟨y,hy,b⟩ := l
  filter_upwards [d.locks h v r (rank_lt hy)] with j g
  exact ⟨_,g,fun x hx => type_mono (fun _ hb => ⟨hb.1,hb.2.trans (b x hx)⟩ :
    proj Y x.toOrd.val ⊆ proj Y y.toOrd.val)⟩
end Data

def Ticket (C : Iteration.Table P) (K : Cuts a b c) (X Y : Set c.ToType) (p : P)
    (W : ℕ → Value P) :=
  ∃ m w, SoundMark C p m ∧ Mark.Yes m a b K.mu X Y w ∧
    ∀ k < height (Mark.guess m (otp Y ω₁)) (otp X ω₁),
      PsiBool.Local p (W k) (w k = true)

def letters (T : Menu.Book P) (i : I) (k : ℕ) :=
  (T.bit i k).val true

theorem local_word (d : Data T C K Y p) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ k < N, PsiBool.Local (d.seq.point j)
      (letters T (Check.index (otp Y ω₁)) k) (d.w k = true) := by
  apply (finite_Iio N).eventually_all.mpr
  intro k _
  filter_upwards [d.bit k] with j e
  intro q l
  have g := Value.down _ l e
  refine ⟨fun v => (T.bit _ _).single q _ _ g v,?_⟩
  intro v
  rwa [v] at g

theorem ticket (h : Iteration.Ladder C) (v : Valid K Y) (l : Ahead a b X Y)
    (al : Align K T C Y p n) (t : ((Menu.demand K T).test Y n X).atCond p) :
    ∃ q ≤ p, Ticket C K X Y q (letters T (Check.index (otp Y ω₁))) := by
  obtain ⟨r,g,k,o⟩ := t p le_rfl
  obtain ⟨d⟩ := get h v r T
  have pass := o _ (d.admits h v (al.down g) k) _ (d.chooses k)
  have ready : ∀ᶠ j in atTop, Mark.Ready (pins C (d.seq.point j)) a b X Y := by
    exact (d.locks h v (by simp [rows]) l.height).and
      ((d.cut h v (by simp [rows]) l.first).and ((d.cut h v (by simp [rows]) l.second).and
        (d.cut h v (by simp [rows]) l.third)))
  let L := height (Menu.ladder d.raw (otp Y ω₁)) (otp X ω₁)
  obtain ⟨j,m,b⟩ := (ready.and (local_word d L)).exists
  have am := d.agrees h v (η := otp Y ω₁) (by simp [rows]) j
  have mark := (Mark.stable m K.mu am (d.agrees h v (by simp [rows]) j)
    (d.agrees h v (by simp [rows]) j) (d.agrees h v (by simp [rows]) j) d.w).mp pass
  refine ⟨_,(d.seq.base j).trans g,_,d.w,sound _ _,⟨m,mark⟩,?_⟩
  rw [← Mark.rigid m.1 am (le_refl (otp X ω₁))]
  exact b

end Sample

end NamedGame

end
end PaperII.HighPath
