import Neutral.Chosen
/-! From a true bounded prediction premise to the rowwise probability guard.
Only membership at the chosen ladder entry is used at each natural index. -/
namespace Neutral.DBool
open Moore Moore.PsiBool Moore.Reading Ordinal MeasureTheory Set Random
open Continuum.Value (all_at)
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {p : Condition μ} {X : Data (Condition μ)} {T : Iteration.Table (Condition μ)}

theorem along_rule (h : Iteration.Ladder T) (s : Sample p X T) (a : CutsAt p X T)
    {d : I} (l : AtLimit d) (m : ℕ) {U : O → O → B μ} {F : I → ℕ → Ω → Prop}
    (v : ∀ (i : I) (k : ℕ), On p (U (lv i) k) (F i k)) :
    On p (along X (lv d) m U)
      (fun x => ∀ n ≥ m, let i := loc (s.N.Z.C x) d n; F i (s.L x i) x) := by
  refine On.allN fun n => (On.of_local (Local.leN p m n)).imp ?_
  apply On.dense
  intro q b
  obtain ⟨r,k,i,w,e⟩ := choose_row h s a d l n q b
  have rule : On p (allO ω fun u => implies (cell X 20 (lv i) u) (U (lv i) u))
      (fun x => F i (s.L x i) x) := by
    apply (On.allN fun u => (s.len i u).imp (v i u)).cast
    exact fun _ => by simp
  refine ⟨r,k,On.rewriteOn (Stable.refl _ _) (On.guarded i e (rule.down (k.trans b))) ?_⟩
  filter_upwards [w] with x eq
  simp only [eq]

theorem predicts (a : Legal p X) (h : Iteration.Ladder T) (s : Sample p X T)
    (c : CutsAt p X T) {d : I} (l : AtLimit d) :
    Holds p (s.N.ok d) := by
  obtain ⟨⟨e,f⟩,g⟩ := a.raw d l
  have u : Holds p (fun x => ∃ m, ∀ n ≥ m,
      Agrees (s.N.f x (loc (s.N.Z.C x) d n)) (s.z x d)) := by
    apply On.get _ e
    apply On.exN
    intro m
    refine (along_rule h s c l m
      (F := fun i l x => ∀ k, k < l → (s.bits x i k = true ↔ s.z x d k = true)) ?_).cast ?_
    · exact fun i j => On.allN fun k => (On.of_local (Local.ltN p k j)).imp
        ((On.of_rep (s.word i k) p).iff (On.of_rep (s.column d k) p))
    · intro x
      rw [s.writer x]
      simp only [Agrees,Pred.word,Fin.forall_iff,← Bool.eq_iff_iff]
  have v : Holds p (fun x => ∀ k, ∃ m, ∀ n ≥ m,
      k < (s.N.f x (loc (s.N.Z.C x) d n)).1) := by
    apply On.get _ f
    refine On.allN fun k => On.exN fun m => ?_
    refine (along_rule h s c l m (F := fun _ l _ => k < l)
      (fun _ j => On.of_local (Local.ltN p k j))).cast ?_
    intro x
    simp only [s.writer x,Pred.word]
  have w : Holds p (fun x => ∃ j, s.N.Z.X x d = column (s.z x d) j) := by
    apply On.get _ g
    apply On.exN
    intro j
    apply (On.allN fun k => On.allN fun n => (On.of_local (a.arith.paired j k n)).imp
      ((On.of_rep (s.stream d k) p).iff (On.of_rep (s.column d n) p))).cast
    intro x
    simp only [forall_eq',← Bool.eq_iff_iff,funext_iff,column]
  filter_upwards [u,v,w,ladderRow h s.link d l p] with x b k j lad
  obtain ⟨i,eq⟩ := j
  have e (n) : lv (loc (s.N.Z.C x) d n) = s.N.Z.C x (lv d) n :=
    lv_lev ((lad.2.1 _).trans (lv_lt _))
  exact ⟨lad,mem_iUnion.mpr ⟨i,fun n => ⟨_,(lv_ord ..).mp ((e n).trans_lt (lad.2.1 n))⟩,
    s.z x d,e,⟨b,k⟩,eq⟩⟩

theorem guard (a : Legal p X) (h : Iteration.Ladder T) (s : Sample p X T)
    (c : CutsAt p X T) : (s.N.guard μ).atCond p :=
  (all_at ..).mpr fun _ => (all_at ..).mpr fun l => (predicts a h s c l).value
end
end Neutral.DBool
