import Neutral.Receipt
import Neutral.RunRec
/-! All final names of small tables are recovered at a stage
assigned by a fixed book independent of the iteration orders. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

abbrev Raw (L : Book θ) :=
  Σ k : Kind, Cells k → {s : Set (Whole L) // #s < θ}
abbrev Input (P : Type) [Preorder P] := Σ k : Kind, Cells k → Value P

theorem names (h : θ.IsInaccessible) (b : Bounded L) : #(Raw L) ≤ θ := by
  have large := (Iteration.Ground.Prepared.of_inaccessible h).large
  rw [Raw,mk_sigma]
  apply (sum_le_mk_mul_iSup _).trans
  refine (mul_le_mul' (mk_le_aleph0.trans h.aleph0_lt.le) ?_).trans_eq
    (mul_eq_self h.aleph0_lt.le)
  apply ciSup_le'
  intro k
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right (sets h (b.whole h))).trans
    (powers h _ ((sizes k).trans_lt large))

def earlier (i : Stage θ) [Preorder (Past L i)] (s : Raw L) : Input (Past L i) :=
  ⟨s.1,fun t => readSet ((fun p => p.cut i) '' (s.2 t).val)⟩

def page (i : Stage θ) [Preorder (Past L i)] : Input (Past L i) :=
  match agenda θ (Raw L) i with
  | none => ⟨.compact,fun _ => ⊥⟩
  | some s => earlier i s

def lift {P R : Type} [Preorder P] [Preorder R] (π : CH.Cut P R) (x : Input P) : Input R :=
  ⟨x.1,fun i => BooleanTest.pull π.map (x.2 i)⟩

theorem every {W : Run L} (h : θ.IsInaccessible) (b : Bounded L) (v : W.Valid)
    (x : @Input (Whole L) W.last) :
    ∃ i, let _ := W.last; let _ := W.before i
         lift (Run.initCut v i) (page i) = x := by
  let _ := W.last
  obtain ⟨k,y⟩ := x
  have cc := Run.chain v h b
  choose s d e using fun i => positive (y i)
  have l (i) : #(s i) < θ := by
    by_contra! a
    obtain ⟨p,q,n,t⟩ := cc.many (fun p : s i => p.val) a
    exact d i p.property q.property (fun g => n (Subtype.ext g)) t
  let z : Raw L := ⟨k,fun i => ⟨s i,l i⟩⟩
  obtain ⟨j,m⟩ := bounded h (Moore.ChainCondition.small_union h.isRegular
    ((sizes k).trans_lt (Iteration.Ground.Prepared.of_inaccessible h).large) l)
  obtain ⟨i,g,f⟩ := later h (names h b) z j
  let _ := W.before i
  let π := Run.initCut v i
  refine ⟨i,?_⟩
  dsimp only [page]
  rw [f]
  apply congrArg (Sigma.mk k)
  funext t
  exact ((e t).symm.trans (π.bits (by
    intro p u
    exact ⟨p.cut i,p.sameCut fun r w => (m p (mem_iUnion.mpr ⟨t,u⟩) w).trans_le g⟩))).symm

end
end Neutral.Long.Weak
