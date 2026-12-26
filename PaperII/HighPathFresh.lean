import PaperII.HighPathSingle

/-!
# Producing a new real at a stage

One densely free bit over the prefix is enough. This property
survives all the remaining blocks and recodings of the stage.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Cardinal Mix

def Free [Preorder X] (x : X → P) :=
  ∃ f : ℕ → Value X, ∀ p, ∃ c : P, c ≤ x p ∧ ∃ n, ∀ d ≤ c,
    ∃ u ≤ p, ∃ v ≤ p, x u ≤ d ∧ x v ≤ d ∧ (f n).atCond u ∧ (f n).no.atCond v

namespace Free
variable [Preorder X] [Preorder Y] {x : X → P} {y : Y → P}

theorem via (h : Free x) (π : Projection Y X) (e : ∀ p, x (π.proj p) = y p)
    (m : Monotone x) : Free y := by
  obtain ⟨f,F⟩ := h
  refine ⟨fun n => BooleanTest.pull π (f n),?_⟩
  intro p
  obtain ⟨c,k,n,b⟩ := F (π.proj p)
  refine ⟨c,k.trans_eq (e p),n,?_⟩
  intro d l
  obtain ⟨u,a,v,g,i,j,w,z⟩ := b d l
  obtain ⟨r,rp,ru⟩ := π.lift p _ a
  obtain ⟨s,sp,sv⟩ := π.lift p _ g
  exact ⟨r,rp,s,sp,(e r).symm.trans_le ((m ru).trans i),(e s).symm.trans_le ((m sv).trans j),
    (f n).down ru w,fun q o => z _ ((π.mono o).trans sv)⟩

omit [Preorder X] [Preorder Y] in
theorem reindex (F : Preorder X) (G : Preorder Y) (h : @Free _ _ _ F x)
    (η : Y → X) (r : Reindex F x G y η) (m : @Monotone X P F _ x) : @Free _ _ _ G y := by
  let _ := F
  let _ := G
  refine h.via ⟨η,fun _ _ l => (r.reflects ..).mp l,fun p t l => by
    obtain ⟨q,_,j⟩ := r.dense t
    exact ⟨q,(r.reflects ..).mpr (j.trans l),j⟩⟩ r.fixed m

end Free

def live (B : Block P X) := @Free P (P × X) _ B.order Prod.fst

theorem live.comp {A : Block P X} (h : live A)
    (B : @Block (P × X) Y A.order) : live (A.comp B) := by
  let _ := A.order
  let _ := (A.comp B).order
  let π : Projection (P × X × Y) (P × X) := by
    let _ := B.order
    refine ⟨fun t => (t.1,t.2.1),fun _ _ l => B.base l,?_⟩
    intro p t l
    exact ⟨(t.1,t.2,p.2.2),B.same l _,le_rfl⟩
  exact Free.via h π (fun _ => rfl) (fun _ _ l => A.base l)

theorem live.cohen (P : Type) [Preorder P] (κ : K) (a : Index κ) : live (add P κ) := by
  let _ := (add P κ).order
  let bit (n : ℕ) := Value.close fun p : Cohen.AddReals (Index κ) =>
    p.val (a,n) = some true
  refine ⟨fun n => Named.pull (bit n),?_⟩
  intro p
  obtain ⟨c,k,x,w⟩ := p.2.total p.1
  obtain ⟨n,j⟩ := (x.fin.image Prod.snd).exists_notMem
  have vacant : (a,n) ∉ x.supp := fun h => j ⟨(a,n),h,rfl⟩
  obtain ⟨u,l,e,_⟩ := x.assign _ true vacant
  obtain ⟨v,m,g,_⟩ := x.assign _ false vacant
  refine ⟨c,k,n,?_⟩
  intro d i
  have z := Value.down _ i w
  refine ⟨(d,Name.pure u),Named.pure_le (i.trans k) z l,
    (d,Name.pure v),Named.pure_le (i.trans k) z m,le_rfl,le_rfl,
    Named.read_bit d u _ ?_,Named.no_bit d v _ ?_⟩
  · intro r o
    exact ⟨r,le_rfl,(o _ (by simp [Cohen.supp,e])).trans e⟩
  intro r o h
  obtain ⟨s,b,t⟩ := h r le_rfl
  have q := ((b.trans o) (a,n) (by simp [Cohen.supp,g])).trans g
  exact Bool.false_ne_true (Option.some.inj (q.symm.trans t))

variable {θ ρ : K} {D : Type}

theorem live.random (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ) (s : #X < ρ) :
    live (Procedure.random r o d s).action := by
  have a : 0 < #(Index (large P)) := by
    rw [mk_ord_toType]
    exact (aleph0_pos.trans aleph0_lt_aleph_one).trans (large_left _)
  let v := Classical.choice (Cardinal.mk_ne_zero_iff.mp a.ne')
  exact (live.cohen P _ v).comp _

theorem live.append {A : Procedure P ρ D} (h : live A.action) (r : Weak.Room ρ)
    (B : @Block (P × A.alphabet) X A.action.order) (s : #X < ρ) (g : @Block.Good _ _ A.action.order B) :
    live (A.append r B s g).action := h.comp _

end
end PaperII.HighPath
