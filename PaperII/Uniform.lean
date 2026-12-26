import PaperII.CHSecondComplete

/-! # The uniformization step on a long prefix

The test remembers the actual input names. For a countable family
of possible conditions deciding one row, a single sparse prescription
works for every one of their lower bounds. -/
namespace PaperII.Uniform
open Moore Moore.Reading Continuum Cardinal Set
open Neutral Neutral.Long Neutral.ListStep Neutral.ListStep.Prefix
open CHSecond
open scoped Classical
noncomputable section
variable {P R E : Type} [Preorder P] [Preorder R] {δ : I} {p q : P}

variable (N : Input P)

def rowTest (d : I) (f : Writer) : Value P :=
  Value.close (fun r => ∃ y : Row d, N.fixes r y ∧ Success y.1 f y.2)

theorem yes {y : Row δ} (a : N.fixes p y) {f : Writer} (g : Success y.1 f y.2) :
    (rowTest N δ f).atCond p :=
  fun q k => ⟨q,le_rfl,y,N.down k a,g⟩

def task (t : Total P) : CHSecond.Task P where
  test := rowTest N
  stable := by
    intro d _ f g F fin e p h q l
    obtain ⟨r,k,y,a,b⟩ := h q l
    obtain ⟨m,c⟩ := finite_tail y.1 fin
    exact ⟨r,k,y,a,same_tail y.1 b ⟨m,fun n v => e _ (y.1.low n) (c n v)⟩⟩
  solve := by
    intro d lim p
    obtain ⟨q,k,y,a⟩ := N.decide t lim p
    let z := listWord (fun _ => y.2)
    exact ⟨q,k,y.1,z,fun f b => yes N a ⟨z,b,0,(listWord_column (fun _ => y.2) 0).symm⟩⟩

def fixed (d : I) : Set P := {r | ∃ y : Row d, N.fixes r y}

theorem sparse (t : Total P) (lim : AtLimit δ) (M : Set P) (mc : M.Countable)
    {B : P → Prop} (g : ∀ p, B p → ∃ q ∈ M, q ∈ fixed N δ ∧ p ≤ q) :
    (task N t).SparseAt δ B := by
  let S := M ∩ fixed N δ
  have : Countable S := (mc.mono (show S ⊆ M from inter_subset_left)).to_subtype
  choose y h using fun q : S => q.property.2
  obtain ⟨C,b⟩ := ladder_exists
  intro η k
  obtain ⟨D,w,z,sp,lo,words,all⟩ := simultaneous (points C b lim) k
    (range fun q => (y q).1) (countable_range _) (range fun q => (y q).2) (countable_range _)
  refine ⟨D,w,sp,lo,?_⟩
  intro f a p v
  obtain ⟨q,m,d,l⟩ := g p v
  let i : S := ⟨q,m,d⟩
  exact yes N (N.down l (h i))
    ⟨z,all _ a _ (mem_range_self i),words _ (mem_range_self i)⟩

theorem success (t : Total P) {M : Input R} {π : Projection R P}
    (e : UBool.ExtendsInput π M N) (h : (task N t).Served π) : UBool.Serves M := by
  obtain ⟨f,g⟩ := h
  refine ⟨f,?_⟩
  intro d lim p
  obtain ⟨q,l,w,a,b⟩ := g d lim p
  obtain ⟨r,k,y,c,z,v,u⟩ := a _ le_rfl
  obtain ⟨s,j,n⟩ := π.lift q r k
  exact ⟨s,j.trans l,z,y,w,UBool.transfer_row e (N.down n c),
    fun i => (f _).down j (b _ (y.1.low i)),v,u⟩

end
end PaperII.Uniform
