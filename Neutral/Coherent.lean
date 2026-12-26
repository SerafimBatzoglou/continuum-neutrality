import Neutral.InputNames
/-! The Boolean guard and answer depend only on the supplied Boolean
values of the names. Agreement is proved separately at each queried row. -/
namespace Neutral.Random
open Moore Moore.Reading Ordinal Set MeasureTheory Filter Continuum
open scoped Classical
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem local_congr {P Q : Ω → Prop} (e : ∀ᵐ x ∂μ, P x ↔ Q x) :
    localValue μ P = localValue μ Q := by
  refine Value.ext fun p => ?_
  rw [value_iff,value_iff]
  have t := ae_restrict_of_ae (s := p.val) e
  exact ⟨fun h => (t.and h).mono fun _ z => z.1.mp z.2,
    fun h => (t.and h).mono fun _ z => z.1.mpr z.2⟩

omit [IsFiniteMeasure μ] in
theorem agree_on {J : Type} [Countable J] {v : J → B μ} {a b : Ω → J}
    (p : ∀ j, Represents (v j) {x | a x = j}) (q : ∀ j, Represents (v j) {x | b x = j}) :
    ∀ᵐ x ∂μ, a x = b x := by
  have h : ∀ᵐ x ∂μ, ∀ j, a x = j ↔ b x = j :=
    ae_all_iff.mpr fun j => ((p j).eq (q j)).mp rfl
  exact h.mono fun x e => ((e (a x)).mp rfl).symm

namespace Raw
variable {u : Raw μ} {N M : Names Ω} (g : u.models N) (h : u.models M)
include g h

omit [IsFiniteMeasure μ] in
theorem stream (i : I) : ∀ᵐ x ∂μ, N.Z.X x i = M.Z.X x i := by
  have t : ∀ᵐ x ∂μ, ∀ k, N.Z.X x i k = true ↔ M.Z.X x i k = true :=
    ae_all_iff.mpr fun k => ((g.1 i k).eq (h.1 i k)).mp rfl
  exact t.mono fun _ v => funext fun k => Bool.eq_iff_iff.mpr (v k)

omit [IsFiniteMeasure μ] in
theorem letter (i : I) : ∀ᵐ x ∂μ, N.f x i = M.f x i :=
  agree_on (g.2.1 i) (h.2.1 i)

omit [IsFiniteMeasure μ] in
theorem row (i : I) : ∀ᵐ x ∂μ, N.Z.C x i.toOrd.val = M.Z.C x i.toOrd.val := by
  by_cases l : AtLimit i
  · let d : Lim := ⟨i,l⟩
    have : Countable (Iio i) := (Branches.initial_countable _).to_subtype
    suffices ∀ᵐ x ∂μ, ∀ n, N.Z.C x i.toOrd.val n = M.Z.C x i.toOrd.val n from
      this.mono fun _ t => funext t
    apply ae_all_iff.mpr
    intro n
    have cov := (Represents.some (g.2.2.1 d n)).full.mp (u.C d n).all
    have same : ∀ᵐ x ∂μ, ∀ j : Iio i,
        N.Z.C x i.toOrd.val n = j.val.toOrd.val ↔ M.Z.C x i.toOrd.val n = j.val.toOrd.val :=
      ae_all_iff.mpr fun j => ((g.2.2.1 d n j).eq (h.2.2.1 d n j)).mp rfl
    filter_upwards [cov,same] with x v e
    obtain ⟨j,b⟩ := mem_iUnion.mp v
    exact Eq.trans b ((e j).mp b).symm
  · exact Eventually.of_forall fun x => funext fun n =>
      (g.2.2.2 i l x n).trans (h.2.2.2 i l x n).symm

omit [IsFiniteMeasure μ] in
theorem cut {η : Ordinal.{0}} (l : η < ω₁) :
    ∀ᵐ x ∂μ, N.Z.C x η = M.Z.C x η := by
  simpa only [Check.index_val l] using row g h (Check.index η)

theorem path (s : Route) (r : Word) :
    s.value μ N.Z.C r = s.value μ M.Z.C r := by
  refine iInf_congr fun δ => iInf_congr fun l => iSup_congr fun t => local_congr ?_
  have b (k) := cut g h (Compact.count_otp (s.F.count δ) k)
  filter_upwards [b ω₁,b s.a,b s.b,b s.c] with x m a v w
  simp only [Route.segment,LadderAt,Pass,Reading.oscillation,imageHeights,m,a,v,w]

theorem guard_eq : N.guard μ = M.guard μ := by
  refine iInf_congr fun δ => iInf_congr fun l => local_congr ?_
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  have a : ∀ᵐ x ∂μ, ∀ i : Iio δ, N.f x i.val = M.f x i.val :=
    ae_all_iff.mpr fun i => letter g h i.val
  filter_upwards [a,row g h δ,stream g h δ] with x y z w
  simp only [Names.ok,LadderAt,Probability.Input.Success,mem_iUnion,mem_ofPred_eq,y,z,w]

theorem gives_eq (δ : I) (r : Word) (a : Names.Assignment Ω δ r) :
    N.gives μ δ r a = M.gives μ δ r a := by
  have : Countable (Iio δ) := (Branches.initial_countable δ).to_subtype
  have old : ∀ᵐ x ∂μ, ∀ i : Iio δ, N.Z.X x i.val = M.Z.X x i.val :=
    ae_all_iff.mpr fun i => stream g h i.val
  have cuts : ∀ᵐ x ∂μ, ∀ i, N.Z.C x (a.v i).toOrd.val = M.Z.C x (a.v i).toOrd.val :=
    ae_all_iff.mpr fun i => row g h (a.v i)
  apply local_congr
  filter_upwards [old,cuts,stream g h δ] with x y z w
  have e : past (N.Z.X x) δ = past (M.Z.X x) δ := funext y
  simp only [Code.Truth,Code.Leaf,e,z,w]

theorem answer_eq : N.answer μ = M.answer μ := by
  refine iSup_congr fun δ => iSup_congr fun _ => iSup_congr fun r =>
    iSup_congr fun s => iSup_congr fun a => ?_
  rw [path g h,gives_eq g h]
end Raw

def interpretation (u : Raw μ) :=
  let N := u.exists_names.choose
  (N.guard μ)ᶜ ⊔ N.answer μ

theorem agrees {u : Raw μ} {N : Names Ω} (h : u.models N) :
    interpretation u = (N.guard μ)ᶜ ⊔ N.answer μ := by
  dsimp only [interpretation]
  rw [Raw.guard_eq u.exists_names.choose_spec h,Raw.answer_eq u.exists_names.choose_spec h]

def named (μ : Measure Ω) [IsFiniteMeasure μ] : B μ :=
  ⨅ u : Raw μ, interpretation u

theorem named_top (h : PhiTree.PFA) (μ : Measure Ω) [IsFiniteMeasure μ] : named μ = ⊤ := by
  refine top_unique (le_iInf fun u => ?_)
  obtain ⟨N,g,b⟩ := u.supply h
  rw [agrees g,b]

end
end Neutral.Random
