import Neutral.DArit
import Neutral.RowSample
/-! Recover the writer and the two streams of bits from the arbitrary
Boolean tables. Lengths need only be functional on the guard. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory Set Random
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Iteration.Table (Condition μ)} {p : Condition μ} {X : Data (Condition μ)}

theorem sample_length (e : (lengths X).atCond p) (i : I) :
    ∃ L : Ω → ℕ, (∀ n, MeasurableSet {x | L x = n}) ∧
      ∀ n : ℕ, On p (cell X 20 (lv i) n) (fun x => n = L x) := by
  choose D h using fun n : ℕ => realize (cell X 20 (lv i) n)
  let U (x : Ω) (n : ℕ) := ∀ k, x ∈ D k ↔ k = n
  have u : Holds p fun x => ∃ n, U x n := by
    apply On.get _ (all_lv.mp e i)
    exact On.exN fun n => On.allN fun k => (On.of_rep (h k) p).iff
      (On.of_local (Local.eqN p k n))
  let L (x : Ω) := if a : ∃ n, U x n then a.choose else 0
  have me (n) : MeasurableSet {x | U x n} := by
    rw [show {x | U x n} = ⋂ k, if k = n then D k else (D k)ᶜ by
      ext x
      simp only [mem_iInter,mem_ofPred_eq,U]
      apply forall_congr'
      intro k
      by_cases a : k = n <;> simp [a]]
    exact MeasurableSet.iInter fun k => by split; exact (h k).1; exact (h k).1.compl
  refine ⟨L,?_,?_⟩
  · intro n
    have a : {x | L x = n} =
        {x | U x n} ∪ ((⋃ k, {x | U x k})ᶜ ∩ { _x | 0 = n}) := by
      ext x
      simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,L]
      split
      · rename_i v
        have z := v.choose_spec
        exact ⟨fun f => .inl (f ▸ z),fun b => (z n).mp
          (((b.resolve_right fun w => w.1 v) n).mpr rfl) |>.symm⟩
      · rename_i v
        exact ⟨fun t => .inr ⟨v,t⟩,fun t => (t.resolve_left fun w => v ⟨_,w⟩).2⟩
    rw [a]
    exact (me n).union ((MeasurableSet.iUnion me).compl.inter (by by_cases o : 0 = n <;> simp [o]))
  · intro n
    have eq : Holds p (fun x => x ∈ D n ↔ n = L x) :=
      Filter.Eventually.mono u fun x b => by rw [show L x = _ from dite_eq_left b]; exact b.choose_spec _
    have d := On.of_rep (F := fun x => x ∈ D n) (h n) p
    refine ⟨fun q l a => ?_,fun q l a => ?_⟩
    · filter_upwards [eq.down l,d.yes q l a] with x b c using b.mp c
    · filter_upwards [eq.down l,d.no q l a] with x b c using fun f => c (b.mpr f)

structure Sample (p : Condition μ) (X : Data (Condition μ)) (T : Iteration.Table (Condition μ)) where
  N : Random.Names Ω
  L : Ω → I → ℕ
  bits : Ω → Stream
  z : Ω → Stream
  writer : ∀ x, N.f x = Pred.word (L x) (bits x)
  link : Link T N.Z.C
  stream : ∀ (i : I) (n : ℕ), Represents (cell X 6 (lv i) n) {x | N.Z.X x i n = true}
  len : ∀ (i : I) (n : ℕ), On p (cell X 20 (lv i) n) (fun x => n = L x i)
  word : ∀ (i : I) (n : ℕ), Represents (cell X 21 (lv i) n) {x | bits x i n = true}
  column : ∀ (i : I) (n : ℕ), Represents (cell X 22 (lv i) n) {x | z x i n = true}

theorem sample (a : Legal p X) (h : Iteration.Ladder T) : Nonempty (Sample p X T) := by
  obtain ⟨Z,mz,l,s⟩ := sampleRows h (fun i k => cell X 6 (lv i) k)
  choose L ml g using sample_length a.total
  choose f hf using fun i => sample_bits (fun n => cell X 21 (lv i) n)
  choose z hz using fun i => sample_bits (fun n => cell X 22 (lv i) n)
  let W := fun x => Pred.word (fun i => L i x) (fun i => f i x)
  have letters (i : I) (w : Piece) : MeasurableSet {x | W x i = w} := by
    have F : Probability.BitMeas m (f i) := fun n => (hf i n).1
    rw [show {x | W x i = w} =
      ⋃ n, {x | L i x = n} ∩ {x | ListStep.piece (f i x) n = w} by
        ext x; simp [W,Pred.word,ListStep.piece]]
    exact MeasurableSet.iUnion fun n => (ml i n).inter (F.pieces _ _)
  exact ⟨⟨⟨Z,mz,W,letters⟩,fun x i => L i x,fun x i => f i x,fun x i => z i x,
    fun _ => rfl,l,s,g,hf,hz⟩⟩
end
end Neutral.DBool
