import PaperII.HighPathReadingPins

/-!
# Single named ladders as compact menus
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

theorem name {X : Type} (F : P → X → Prop)
    (dense : ∀ p, ∃ q ≤ p, ∃ x, F q x)
    (down : ∀ ⦃p q x⦄, q ≤ p → F p x → F q x) :
    ∃ M : Mix.Name P X, ∀ p x, (M.val x).atCond p → ∃ q ≤ p, F q x := by
  obtain ⟨B,s⟩ := PsiBool.Choice.choose F dense down
  have full (p : P) : ∃ q ≤ p, ∃ x, (B.holds (· = x)).atCond q := by
    obtain ⟨q,k,x,b⟩ := B.full p
    exact ⟨q,k,x,(B.local_at b (· = x)).of rfl⟩
  have one (p x y) (a : (B.holds (· = x)).atCond p) (b : (B.holds (· = y)).atCond p) :
      x = y := by
    obtain ⟨q,k,v,j⟩ := B.full p
    exact ((B.local_at j (· = x)).get (Value.down _ k a)).symm.trans
      ((B.local_at j (· = y)).get (Value.down _ k b))
  refine ⟨⟨fun x => B.holds (· = x),one,full⟩,?_⟩
  intro p x o
  obtain ⟨q,k,v,j⟩ := B.full p
  rw [← (B.local_at j (· = x)).get (Value.down _ k o)]
  exact ⟨q,k,s _ _ j⟩

def bit (x : Value P) : Mix.Name P Bool where
  val b := if b then x else x.no
  single := by
    intro p a b u v
    cases a <;> cases b
    · rfl
    · exact (u p le_rfl v).elim
    · exact (v p le_rfl u).elim
    rfl
  total p := by
    by_cases h : ∃ q ≤ p, x.atCond q
    · obtain ⟨q,k,g⟩ := h
      exact ⟨q,k,true,g⟩
    exact ⟨p,le_rfl,false,fun q k g => h ⟨q,k,g⟩⟩

def Chosen (C : Iteration.Table P) (i : I) (k : ℕ) (p : P) (x : Menu.Column) :=
  Order.IsSuccLimit i.toOrd.val →
    (∃ j, (C (toMu i,k,j)).atCond p ∧ lev (PsiBool.point j) ∈ x.1) ∧
    (lower i k < i → ∃ j, (C (toMu i,x.2,j)).atCond p ∧ toMu (lower i k) ≤ j)

theorem chosen (h : Iteration.Ladder C) (i : I) (k : ℕ) :
    ∃ M : Mix.Name P Menu.Column, ∀ p x, (M.val x).atCond p → ∃ q ≤ p, Chosen C i k q x := by
  apply name
  · intro p
    by_cases l : Order.IsSuccLimit i.toOrd.val
    · have g : Order.IsSuccLimit (PsiBool.point (toMu i)) := by rwa [val]
      obtain ⟨q,v,j,w⟩ := (some_at ..).mp ((h _ g p).1 k) p le_rfl
      by_cases t : lower i k < i
      · have f : toMu (lower i k) < toMu i := by
          rw [← points,val,val]
          exact ToType.mk.symm.lt_iff_lt.mpr t
        obtain ⟨r,u,n,s⟩ := (some_at ..).mp ((h _ g q).2.2.2.2 _ f) q le_rfl
        obtain ⟨a,b,y,e⟩ := (some_at ..).mp s r le_rfl
        exact ⟨a,b.trans (u.trans v),({lev (PsiBool.point j)},n),fun _ =>
          ⟨⟨j,Value.down _ (b.trans u) w,Finset.mem_singleton_self _⟩,fun _ =>
            ⟨y.val,e,y.property⟩⟩⟩
      exact ⟨q,v,({lev (PsiBool.point j)},0),fun _ =>
        ⟨⟨j,w,Finset.mem_singleton_self _⟩,fun x => (t x).elim⟩⟩
    exact ⟨p,le_rfl,(∅,0),fun o => (l o).elim⟩
  intro p q x l g t
  obtain ⟨⟨j,a,b⟩,r⟩ := g t
  refine ⟨⟨j,Value.down _ l a,b⟩,?_⟩
  intro v
  obtain ⟨k,f,s⟩ := r v
  exact ⟨k,Value.down _ l f,s⟩

def single (h : Iteration.Ladder C) (W : I → ℕ → Value P) : Menu.Book P where
  col i _ k := (chosen h i k).choose
  bit i k := bit (W i k)

theorem tracks (h : Iteration.Ladder C) (W : I → ℕ → Value P)
    (v : ValidIndex η) (p : P) : Tracks (single h W) C η 0 p := by
  intro q _ k x o
  obtain ⟨t,l,g⟩ := (chosen h (Check.index η) k).choose_spec q x o
  have j : Order.IsSuccLimit (Check.index η).toOrd.val := by rw [Check.index_val v.1]; exact v.2
  obtain ⟨⟨a,b,c⟩,e⟩ := g j
  have u := (h (idx η) (limit_idx v) t).2.1
  constructor
  · intro i d
    rwa [u k i a (Value.down _ l d) b]
  intro l' i d
  have f : lower (Check.index η) k < Check.index η := by
    apply (ToType.mk.symm.lt_iff_lt).mp
    change (lower (Check.index η) k).toOrd.val < (Check.index η).toOrd.val
    rwa [Check.index_val v.1]
  obtain ⟨z,w,y⟩ := e f
  rwa [u x.2 i z (Value.down _ l d) w]

theorem aligns (h : Iteration.Ladder C) (W : I → ℕ → Value P)
    (v : Valid K Y) (p : P) : Align K (single h W) C Y p 0 :=
  fun _ e => ⟨0,le_rfl,tracks h W (v _ e) p⟩


end Sample

end NamedGame

end
end PaperII.HighPath
