import Neutral.UNames
/-! Build the five output relations in U from the success names. -/
namespace Neutral.UBool
open Moore Moore.PsiBool Moore.Reading ListStep ListStep.Prefix DBool Ordinal Set
open Moore.Reading.Check.Arithmetic
open Continuum (Value)
open Continuum.Value (some_at imp_at)
noncomputable section
variable {P : Type} [Preorder P] {p q : P} {X : Data P} {T : Iteration.Table P} {δ : I}
  {f : WriterName P} {Z : I → Choice P Moore.Word}

def pad (s : Piece) (k : ℕ) := if h : k < s.1 then s.2 ⟨k,h⟩ else false

def graphs (f : WriterName P) (Z : I → Choice P Moore.Word) : Data P := fun k u =>
  match k,u with
  | 17,[i,j,l] => Value.const _ (number i + number j = number l)
  | 18,[i,j,l] => Value.const _ (number i * number j = number l)
  | 20,[i,j,_] => (f (lev i)).holds (fun s => number j = s.1)
  | 21,[i,j,_] => (f (lev i)).holds (fun s => pad s (number j) = true)
  | 22,[i,j,_] => (Z (lev i)).holds (fun z => z (number j) = true)
  | _,_ => ⊥

abbrev G (X : Data P) (f : WriterName P) (Z : I → Choice P Moore.Word) :=
  join X (graphs f Z)

theorem arithmetic (p : P) : Calc p (G X f Z) := by
  constructor
  · intro i j k
    change Local p (Value.const _ (number i + number j = number k)) _
    simp only [number_nat]
    exact Local.const _ _
  · intro i j k
    change Local p (Value.const _ (number i * number j = number k)) _
    simp only [number_nat]
    exact Local.const _ _

theorem checked {G : Data P} (a : Calc p G) : (DBool.check G).atCond p := by
  have b : Laws (fun i j k => i+j=k) (fun i j k => i*j=k) := laws_iff.mpr (by simp)
  exact ⟨(Local.allN fun i => Local.allN fun j => Local.allN fun k =>
      (zero_local p j).imp ((a.add i j k).iff (Local.eqN p i k))).of b.1,
    (Local.allN fun i => Local.allN fun j => Local.allN fun u => Local.allN fun k =>
      (next_local p j u).imp ((a.add i u k).iff
        (Local.exN fun v => (a.add i j v).and (next_local p v k)))).of b.2.1,
    (Local.allN fun i => Local.allN fun j => Local.allN fun k =>
      (zero_local p j).imp ((a.mul i j k).iff (zero_local p k))).of b.2.2.1,
    (Local.allN fun i => Local.allN fun j => Local.allN fun u => Local.allN fun k =>
      (next_local p j u).imp ((a.mul i u k).iff
        (Local.exN fun v => (a.mul i j v).and (a.add v i k)))).of b.2.2.2⟩

theorem size_at {i : I} {s : Piece} (e : (f i).pick p s) (n : ℕ) :
    Local p (cell (G X f Z) 20 (lv i) n) (n = s.1) := by
  change Local p ((f (lev (lv i))).holds (fun s => number n = s.1)) _
  rw [lev_lv,number_nat]
  exact (f i).local_at e _

theorem letter_at {i : I} {s : Piece} (e : (f i).pick p s) (n : ℕ) :
    Local p (cell (G X f Z) 21 (lv i) n) (pad s n = true) := by
  change Local p ((f (lev (lv i))).holds (fun s => pad s (number n) = true)) _
  rw [lev_lv,number_nat]
  exact (f i).local_at e _

theorem column_at {z : Moore.Word} (e : (Z δ).pick p z) (n : ℕ) :
    Local p (cell (G X f Z) 22 (lv δ) n) (z n = true) := by
  change Local p ((Z (lev (lv δ))).holds (fun z => z (number n) = true)) _
  rw [lev_lv,number_nat]
  exact (Z δ).local_at e _

theorem total_at (p : P) : (lengths (G X f Z)).atCond p := by
  refine all_lv.mpr fun i => Value.regular _ ?_
  intro q _
  obtain ⟨r,k,s,a⟩ := (f i).full q
  exact ⟨r,k,exO_at (natCast_lt_omega0 s.1) (all_num.mpr fun n =>
    ((size_at a n).iff (Local.eqN r n s.1)).of Iff.rfl)⟩

theorem input_at (h : Iteration.Ladder T) {y : Row δ}
    (e : (inputsOf h X).fixes p y) (n : ℕ) :
    Local p (cell X 6 (lv δ) n) (y.2 n = true) := by
  have b := e.2 n
  intro q l
  cases m : y.2 n <;> simp only [m,Bool.false_eq_true,ite_true,ite_false] at b ⊢
  · exact iff_of_false (fun a => b q l a) id
  exact iff_of_true (Value.down _ l b) trivial

theorem at_entry (h : Iteration.Ladder T) (c : CutsAt p X T)
    (l : q ≤ p) (m : AtLimit δ) {y : Row δ} (e : (inputsOf h X).fixes q y)
    (n : ℕ) (j : I) :
    Local q (entry X (lv δ) n (lv j)) (y.1.seq n = j) := by
  have row (u : I) : Local q (X 5 [lv δ,n,lv u]) (y.1.seq n < u) := by
    intro t k
    rw [c _ _ _ (lv_lt _) (natCast_lt_omega0 n) (lv_lt _) t (k.trans l),
      compare_at h (lv_lt δ) m (i := ix (y.1.seq n)) (n := n) (e.1 n) _ t k,
      ix,point_index,lv_ord]
  apply (Local.all (a := ω₁) (fun u => (row u).iff (Local.lt q j u))).cast
  constructor
  · exact fun g => le_antisymm
      (le_of_not_gt fun v => lt_irrefl _ ((g _).mpr v))
      (le_of_not_gt fun v => lt_irrefl j ((g j).mp v))
  · rintro rfl
    exact fun _ => Iff.rfl
end
end Neutral.UBool
