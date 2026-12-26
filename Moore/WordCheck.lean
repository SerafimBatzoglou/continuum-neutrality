import Moore.NodeCheck

/-!
# Witnesses for presentations and finite-prefix agreement

The unary predicate and strict order of a countable ordinal are encoded at
odd positions and paired even positions, respectively. Every such ordinal
supporting a ladder has a presentation for every key.
-/
namespace Moore.Reading.Check

open Set Ordinal
open scoped Classical
noncomputable section

variable {a b c : O} {C : LadderTable} {hc : ω₁ < c} {X Y : Set c.ToType}
  {A : Set I} {u : ℕ → Bool} {B Z : Chart c}

/-- A bijection from ω onto the ordinals below the μ-cut, with both
predicates checked on its graph. -/
def Presentation (d : I) (u : ℕ → Bool) (A : Set I) (f : ℕ → I) : Prop :=
  (∀ n, f n < d) ∧
  (∀ i, i < d → ∃ n, f n = i) ∧
  (∀ m n, f m = f n → m = n) ∧
  (∀ m n, f m < f n ↔ u (2 * Nat.pair m n) = true) ∧
  (∀ n, f n ∈ A ↔ u (2 * n + 1) = true)

theorem present_iff (h : Correct a b Y Z) :
    (∃ e, Presentation Z.mu u A e) ↔ Presents (oscillation C a b c hc) Y u A := by
  have ok (i : I) : (oscillation C a b c hc).cut i ∈ Y ↔ i < Z.mu := by
    change embedCut hc i ∈ Y ↔ _
    have e : (embedCut hc i).toOrd.val = i.toOrd.val := by simp [embedCut,ToType.toOrd]
    rw [h.init _ (e.trans_lt i.toOrd.property),e]
    exact ToType.mk.symm.lt_iff_lt
  constructor
  · rintro ⟨f,hf,hs,hi,ho,hp⟩
    let g : ℕ → {i : I // (oscillation C a b c hc).cut i ∈ Y} :=
      fun n => ⟨f n,(ok _).mpr (hf n)⟩
    have inj : Function.Injective g :=
      fun m n e => hi m n (congrArg (fun x => x.val) e)
    have sur : Function.Surjective g := by
      intro i
      obtain ⟨n,hn⟩ := hs _ ((ok _).mp i.property)
      exact ⟨n,Subtype.ext hn⟩
    exact ⟨Equiv.ofBijective g ⟨inj,sur⟩,ho,hp⟩
  · rintro ⟨e,ho,hp⟩
    refine ⟨fun n => (e n).val,fun n => (ok _).mp (e n).property,?_,
      fun m n he => e.injective (Subtype.ext he),ho,hp⟩
    intro i hi
    obtain ⟨n,hn⟩ := e.surjective ⟨i,(ok i).mpr hi⟩
    exact ⟨n,congrArg (fun x => x.val) hn⟩

/-- A concrete target word at a countably infinite ordinal. -/
def target {d : I} (e : ℕ ≃ Iio d) (A : Set I) (k : ℕ) : Bool :=
  if k % 2 = 0 then decide (e (Nat.unpair (k/2)).1 < e (Nat.unpair (k/2)).2)
  else decide ((e (k/2)).val ∈ A)

theorem target_ok {d : I} (e : ℕ ≃ Iio d) (A : Set I) :
    Presentation d (target e A) A (fun n => (e n).val) := by
  refine ⟨fun n => (e n).property,?_,fun m n h => e.injective (Subtype.ext h),?_,?_⟩
  · intro i hi
    obtain ⟨n,hn⟩ := e.surjective ⟨i,hi⟩
    exact ⟨n,congrArg (fun x => x.val) hn⟩
  · intro m n
    simp only [target,show 2 * Nat.pair m n % 2 = 0 by omega,ite_true,
      show 2 * Nat.pair m n / 2 = Nat.pair m n by omega,Nat.unpair_pair,decide_eq_true_eq]
    exact Iff.rfl
  · intro n
    simp only [target,show (2 * n + 1) % 2 ≠ 0 by omega,ite_false,
      show (2 * n + 1) / 2 = n by omega,decide_eq_true_eq]

theorem presentation_exists {d : I} (hl : LadderAt C d.toOrd.val) (A : Set I) :
    ∃ u e, Presentation d u A e := by
  let f (n : ℕ) : I := index (C d.toOrd.val n)
  have eq (n) : (f n).toOrd.val = C d.toOrd.val n :=
    index_val ((hl.2.1 n).trans d.toOrd.property)
  let g (n : ℕ) : Iio d := ⟨f n,ToType.mk.symm.lt_iff_lt.mp ((eq n).trans_lt (hl.2.1 n))⟩
  have hi : Function.Injective g := by
    intro m n h
    apply hl.1.injective
    exact (eq m).symm.trans ((congrArg (fun x : Iio d => x.val.toOrd.val) h).trans (eq n))
  let _ : Infinite (Iio d) := Infinite.of_injective g hi
  let _ : Countable (Iio d) := (Branches.initial_countable d).to_subtype
  let _ : Encodable (Iio d) := Encodable.ofCountable _
  let _ : Denumerable (Iio d) := Denumerable.ofEncodableOfInfinite _
  exact ⟨_,_,target_ok (Denumerable.eqv (Iio d)).symm A⟩

/-- The target code works for every table at the address, once one ladder
on the μ-projection exists. -/
theorem target_exists (a b : O) (hc : ω₁ < c) (h : Y.Countable) (hy : InitialMu Y)
    (hl : LadderAt C (otp Y ω₁)) (A : Set I) :
    ∃ u, ∀ D, Presents (oscillation D a b c hc) Y u A := by
  have hz := chart_ok a b h hy
  rw [hz.mu.length] at hl
  obtain ⟨u,e,he⟩ := presentation_exists hl A
  exact ⟨u,fun _ => (present_iff hz).mp ⟨e,he⟩⟩

/-- Test k with the displayed cutoff n. The post-cutoff predicates expand
into bounded formulas instead of extra sets quantified inside the test. -/
def At (P : Table) (a b : O) (X : Set c.ToType) (Z : Chart c)
    (u : ℕ → Bool) (n k : ℕ) (f : ℕ → ℕ) : Prop :=
  Bit (Attained P X a Z.rank Z.first n) (Attained P X b Z.rank Z.second n)
    (Attained P X c Z.rank Z.last n) k (u k) f

theorem at_iff (sub : X ⊆ Y) (h : Correct a b Y Z) (n k : ℕ) :
    (∃ f, At (table C) a b X Z u n k f) ↔
      Scan.read (imageHeights C X Y a n) (imageHeights C X Y b n)
        (imageHeights C X Y c n) k = some (u k) := by
  unfold At
  rw [bit_iff,attained_eq sub h.first,attained_eq sub h.second,attained_eq sub h.last]

def Passes (P : Table) (a b : O) (X : Set c.ToType) (B Z : Chart c)
    (u : ℕ → Bool) (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ n : ℕ, Height P Z.mu B.mu n ∧ ∀ k < n, At P a b X Z u n k (f k)

theorem passes_iff (sub : X ⊆ Y) (hx : Correct a b X B) (hy : Correct a b Y Z) :
    (∃ f, Passes (table C) a b X B Z u f) ↔ Pass C a b hc X Y u := by
  let n := height (C (otp Y ω₁)) (otp X ω₁)
  have eq (m : ℕ) : Height (table C) Z.mu B.mu m ↔ n = m := by
    unfold n
    rw [height_iff,hx.mu.length,hy.mu.length]
  constructor
  · rintro ⟨f,m,hm,hf⟩
    obtain rfl := (eq m).mp hm
    exact fun k hk => (at_iff sub hy n k).mp ⟨f k,hf k hk⟩
  · intro h
    have ex (k : ℕ) : ∃ g, k < n → At (table C) a b X Z u n k g := by
      by_cases hk : k < n
      · obtain ⟨g,hg⟩ := (at_iff (C := C) (u := u) sub hy n k).mpr (h k hk)
        exact ⟨g,fun _ => hg⟩
      · exact ⟨fun _ => 0,fun h => (hk h).elim⟩
    choose f hf using ex
    exact ⟨f,n,(eq n).mpr rfl,hf⟩

end
end Moore.Reading.Check
