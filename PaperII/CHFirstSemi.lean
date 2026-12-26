import PaperII.CHFirstLift

/-! # Semigenericity tests on one countable code

An output consists of four sequences of countable ordinals. Both
the question and its possible outputs live in the existing ground
language of tags. A question is simply the graph on a dense set.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

open Neutral.ListStep

abbrev Small := Fin 4 → ℕ → I

def assigned (j : Small ↪ Option E) (d : Set P) (f : P → Small) : Set (P × Option E) :=
  (fun p => (p,j (f p))) '' d

def output (j : Small ↪ Option E) (x : Small) : Set (P × Option E) :=
  range (fun p : P => (p,j x))

omit [Preorder P] in
theorem output_inj [Nonempty P] (j : Small ↪ Option E) :
    Function.Injective (output (P := P) j) := by
  intro x y h
  obtain ⟨_,k⟩ := show (Classical.arbitrary P,j x) ∈ output (P := P) j y from
    h ▸ (show (Classical.arbitrary P,j x) ∈ output (P := P) j x from mem_range_self _)
  exact j.injective (Prod.mk.inj k).2.symm

def master (j : Small ↪ Option E) (S : Set (HighPath.Tag P (P × Option E))) (r : P) : Prop :=
  ∀ d f, after (assigned j d f) ∈ S → Prefix.Dense d →
    ∀ p ≤ r, ∃ q ∈ d, Compatible p q ∧ after (output j (f q)) ∈ S

theorem master_down {j : Small ↪ Option E} {S : Set (HighPath.Tag P (P × Option E))} {p q : P}
    (h : master j S p) (l : q ≤ p) : master j S q :=
  fun d f m a v k => h d f m a v (k.trans l)

def Well (a b : O) {c : O} (Y : Set c.ToType) :=
  ∀ k ∈ ({ω₁,a,b,c} : Set O), Order.IsSuccLimit (otp Y k)

theorem open_often {k : O} (h : k ≤ c) (n : ℵ₁ < Order.cof k.ToType) :
    Often fun S => Order.IsSuccLimit (otp (m.points S) k) := by
  let x := Classical.choice (large_nonempty n)
  have a := Often.include_one (m (up h x))
  have b : Often fun S => ∀ i : k.ToType, up h i ∈ m.points S →
      ∃ j : k.ToType, up h j ∈ m.points S ∧ i < j := by
    apply visit (m.injective.comp (up_mono h).injective)
    intro i
    obtain ⟨j,l⟩ := Game.count_bound n (countable_singleton i)
    exact (Often.include_one (m (up h j))).mono fun _ r => ⟨j,r,l _ (mem_singleton _)⟩
  refine (a.and b).mono ?_
  rintro S ⟨p,g⟩
  rw [Order.isSuccLimit_iff_of_orderBot,otp,isSuccPrelimit_type_lt_iff]
  refine ⟨type_ne_zero_iff_nonempty.mpr ⟨⟨up h x,p,(up_val h x).trans_lt x.toOrd.property⟩⟩,⟨?_⟩⟩
  rintro ⟨z,v,d⟩
  obtain ⟨i,rfl⟩ := up_onto h d
  obtain ⟨j,l,k⟩ := g i v
  exact ⟨⟨up h j,l,(up_val h j).trans_lt j.toOrd.property⟩,up_mono h k⟩

theorem mu_often : Often fun S => Order.IsSuccLimit (otp (m.points S) ω₁) := by
  let h := T.cuts.mu.le
  let x : I := ToType.mk ⟨0,omega_pos 1⟩
  have a := Often.include_one (m (up h x))
  have b := Marks.visit_mu m T.cuts.toCuts fun i =>
    Often.include_one (m (up h (Tower.next i)))
  refine (a.and b).mono ?_
  rintro S ⟨p,g⟩
  rw [Order.isSuccLimit_iff_of_orderBot,otp,isSuccPrelimit_type_lt_iff]
  refine ⟨type_ne_zero_iff_nonempty.mpr ⟨⟨up h x,p,(up_val h x).trans_lt x.toOrd.property⟩⟩,⟨?_⟩⟩
  rintro ⟨z,v,d⟩
  obtain ⟨i,rfl⟩ := up_onto h d
  exact ⟨⟨_,g i v,(up_val h _).trans_lt (Tower.next i).toOrd.property⟩,
    up_mono h (Tower.next_high _)⟩

theorem well_often : Often fun S => Well a b (m.points S) := by
  have k := T.cuts
  refine ((mu_often m).and ((open_often m k.a_le k.sizes.a).and
    ((open_often m k.b_le k.sizes.largeB).and
      (open_often m (le_refl c) k.sizes.largeC)))).mono ?_
  rintro S ⟨a,b,c,d⟩ k (rfl|rfl|rfl|m)
  · exact a
  · exact b
  · exact c
  exact (mem_singleton_iff.mp m).symm ▸ d

end
end PaperII.CHFirst
