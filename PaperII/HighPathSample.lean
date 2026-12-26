import PaperII.HighPathCompactStep

/-!
# Interpreting a menu at a named ladder

At positive indices the menu is required to contain the possible
ladder entries and to give uniform reach. Both tests are local to
the prefix cone and may use different budgets on the four rows.
The evaluation of a single late pair requires only countably many
dense decisions, so it can always be made on ground ladders.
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



def toMu (i : I) : Moore.Iteration.Mu := PsiBool.index (lv_lt i)

@[simp] theorem val (i : I) : point (toMu i) = i.toOrd.val := point_index _

def idx (η : O) := toMu (Check.index η)

theorem exact_idx (h : η < ω₁) : point (idx η) = η :=
  (val _).trans (Check.index_val h)

theorem index (h : η < ω₁) : idx η = PsiBool.index h :=
  (point_eq ..).mp ((exact_idx h).trans (point_index _).symm)

theorem limit_idx (h : ValidIndex η) : Order.IsSuccLimit (point (idx η)) := by
  rw [exact_idx h.1]
  exact h.2

def Valid (K : Cuts a b c) (Y : Set c.ToType) := ∀ η ∈ rows K Y, ValidIndex η

def Tracks (T : Menu.Book P) (C : Iteration.Table P) (η : O) (m : ℕ) (p : P) :=
  ∀ q ≤ p, ∀ k v, ((T.col (Check.index η) m k).val v).atCond q →
    (∀ i, (C (idx η,k,i)).atCond q → lev (point i) ∈ v.1) ∧
    ((lower (Check.index η) k).toOrd.val < η → ∀ i, (C (idx η,v.2,i)).atCond q →
      toMu (lower (Check.index η) k) ≤ i)

def Align (K : Cuts a b c) (T : Menu.Book P) (C : Iteration.Table P)
    (Y : Set c.ToType) (p : P) (n : ℕ) :=
  ∀ η ∈ rows K Y, ∃ m ≤ n, Tracks T C η m p

theorem Align.down (h : Align K T C Y p n) (l : q ≤ p) : Align K T C Y q n := by
  intro η r
  obtain ⟨m,s,t⟩ := h η r
  exact ⟨m,s,fun _ k => t _ (k.trans l)⟩

def pick (C : Iteration.Table P) (η : O) (k : ℕ) : Set P :=
  {p | ∃ i, (C (idx η,k,i)).atCond p}

def reach (C : Iteration.Table P) (η : O) (k : ℕ) : Set P :=
  {p | toMu (lower (Check.index η) k) < idx η →
    ∃ m i, toMu (lower (Check.index η) k) ≤ i ∧ (C (idx η,m,i)).atCond p}

theorem reach_dense (h : Iteration.Ladder C) (g : ValidIndex η) (k : ℕ) (p : P) :
    ∃ q ≤ p, q ∈ reach C η k := by
  by_cases o : toMu (lower (Check.index η) k) < idx η
  · obtain ⟨q,v,n,f⟩ := (some_at ..).mp ((h _ (limit_idx g) p).2.2.2.2 _ o) p le_rfl
    obtain ⟨r,t,i,u⟩ := (some_at ..).mp f q le_rfl
    exact ⟨r,t.trans v,fun _ => ⟨n,_,i.property,u⟩⟩
  exact ⟨p,le_rfl,fun e => (o e).elim⟩

def tasks (C : Iteration.Table P) (T : Menu.Book P) (K : Cuts a b c) (Y : Set c.ToType) :=
  (⋃ η ∈ rows K Y, range (pick C η) ∪ range (reach C η)) ∪
  range fun k => {p | ∃ b, ((T.bit (Check.index (otp Y ω₁)) k).val b).atCond p}

theorem approx (h : Iteration.Ladder C) (v : Valid K Y) (p : P) (T : Menu.Book P) :
    Nonempty (Approx p (tasks C T K Y)) := by
  apply sequence
  · exact ((Menu.few K Y).countable.biUnion fun _ _ =>
      (countable_range _).union (countable_range _)).union (countable_range _)
  rintro E (k|⟨i,rfl⟩) q _
  · obtain ⟨η,r,k⟩ := mem_iUnion₂.mp k
    rcases k with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact (some_at ..).mp ((h _ (limit_idx (v η r)) q).1 i) q le_rfl
    exact reach_dense h (v η r) i q
  exact (T.bit (Check.index (otp Y ω₁)) i).total q

abbrev Route := I → ℕ → Iteration.Mu

structure Data (T : Menu.Book P) (C : Iteration.Table P) (K : Cuts a b c)
    (Y : Set c.ToType) (p : P) where
  seq : Approx p (tasks C T K Y)
  route : Route
  w : Moore.Word
  val : ∀ η ∈ rows K Y, ∀ k, ∀ᶠ j in atTop,
    (C (idx η,k,route (Check.index η) k)).atCond (seq.point j)
  high : ∀ η ∈ rows K Y, ∀ k, toMu (lower (Check.index η) k) < idx η →
    ∃ m, toMu (lower (Check.index η) k) ≤ route (Check.index η) m
  bit : ∀ k, ∀ᶠ j in atTop,
    ((T.bit (Check.index (otp Y ω₁)) k).val (w k)).atCond (seq.point j)

theorem get (h : Iteration.Ladder C) (v : Valid K Y) (p : P) (T : Menu.Book P) :
    Nonempty (Data T C K Y p) := by
  obtain ⟨s⟩ := approx h v p T
  have val (i : I) (k : ℕ) : ∃ x, ∀ η ∈ rows K Y, Check.index η = i →
      ∀ᶠ j in atTop, (C (idx η,k,x)).atCond (s.point j) := by
    by_cases e : ∃ η ∈ rows K Y, Check.index η = i
    · obtain ⟨η,r,rfl⟩ := e
      obtain ⟨n,x,b⟩ := s.meets _ (.inl (mem_iUnion₂.mpr ⟨η,r,.inl (mem_range_self k)⟩))
      refine ⟨x,?_⟩
      intro ξ _ l
      have z : idx ξ = idx η := congrArg toMu l
      rw [z]
      filter_upwards [eventually_ge_atTop n] with j k
      exact Value.down _ (s.down k) b
    exact ⟨toMu i,fun η r l => (e ⟨η,r,l⟩).elim⟩
  choose f F using val
  have bit (k : ℕ) : ∃ w, ∀ᶠ j in atTop,
      ((T.bit (Check.index (otp Y ω₁)) k).val w).atCond (s.point j) := by
    obtain ⟨n,w,b⟩ := s.meets _ (.inr (mem_range_self k))
    refine ⟨w,?_⟩
    filter_upwards [eventually_ge_atTop n] with j t
    exact Value.down _ (s.down t) b
  choose w W using bit
  refine ⟨⟨s,f,w,fun η r k => F _ k η r rfl,?_,W⟩⟩
  intro η r k l
  obtain ⟨n,b⟩ := s.meets _ (.inl (mem_iUnion₂.mpr ⟨η,r,.inr (mem_range_self k)⟩))
  obtain ⟨m,i,o,g⟩ := b l
  obtain ⟨j,t,u⟩ := ((F _ m η r rfl).and (eventually_ge_atTop n)).exists
  refine ⟨m,?_⟩
  rwa [(h _ (limit_idx (v η r)) (s.point j)).2.1 _ _ _ t (Value.down _ (s.down u) g)]

namespace Data
variable (d : Data T C K Y p)
def raw : Raw := fun i n => lev (point (d.route i n))

theorem exact_val (η : O) (k : ℕ) :
    Menu.ladder d.raw η k = point (d.route (Check.index η) k) :=
  lv_lev (point_lt _)

theorem lower_lt (v : ValidIndex η) (e : (lower (Check.index η) k).toOrd.val < η) :
    toMu (lower (Check.index η) k) < idx η := by
  rw [← points,Sample.val,exact_idx v.1]
  exact e

theorem lower_le {i : Iteration.Mu} (e : toMu (lower (Check.index η) k) ≤ i) :
    (lower (Check.index η) k).toOrd.val ≤ point i := by
  rw [← Sample.val]
  exact not_lt.mp (fun h => e.not_gt ((points ..).mp h))

theorem ladder (h : Iteration.Ladder C) (v : Valid K Y) (r : η ∈ rows K Y) :
    LadderAt (Menu.ladder d.raw) η := by
  refine ⟨?_,?_,?_⟩
  · intro i j e
    obtain ⟨n,l,k⟩ := ((d.val η r i).and (d.val η r j)).exists
    rw [d.exact_val,d.exact_val,points]
    exact (h _ (limit_idx (v _ r)) _).2.2.2.1 i j e _ _ l k
  · intro i
    obtain ⟨n,l⟩ := (d.val η r i).exists
    rw [d.exact_val]
    exact ((points ..).mpr ((h _ (limit_idx (v _ r)) _).2.2.1 _ _ l)).trans_eq
      (exact_idx (v _ r).1)
  intro ξ e
  obtain ⟨k,l⟩ := Menu.covers (v _ r).1 ξ e
  rw [← l] at e ⊢
  obtain ⟨m,q⟩ := d.high η r k (lower_lt (v _ r) e)
  exact ⟨m,by rw [d.exact_val]; exact lower_le q⟩

theorem admits (h : Iteration.Ladder C) (v : Valid K Y) (a : Align K T C Y p n) (j : ℕ) :
    Menu.admits T K Y p n j d.raw := by
  intro η r
  obtain ⟨m,e,o⟩ := a η r
  refine ⟨d.ladder h v r,m,e,?_⟩
  intro k _ x u
  obtain ⟨l,z,w⟩ := ((d.val η r k).and (d.val η r x.2)).exists
  have b := o _ (d.seq.base l) _ _ (Value.down _ (d.seq.base l) u)
  exact ⟨b.1 _ z,fun e => by rw [d.exact_val]; exact lower_le (b.2 e _ w)⟩

theorem chooses (j : ℕ) : Menu.chooses T Y p j d.w := by
  intro k _ x o
  obtain ⟨n,v⟩ := (d.bit k).exists
  exact (T.bit _ _).single _ _ _ v (Value.down _ (d.seq.base n) o)
end Data

end Sample

end NamedGame

end
end PaperII.HighPath
