import Neutral.Inside

/-! Construct the two-step generic filter inside the countable
model. Its projection is exactly G. -/
namespace Neutral.ListStep.Prefix
open Moore Moore.Reading Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P} {δ : I}
variable {M : Inside N δ} {G : Set P} {D : Set I} {w : Writer} {a : Pair N}

structure Lift (M : Inside N δ) (G : Set P) (a : Pair N) (H : Set (Pair N)) : Prop where
  inside : ∀ x ∈ H, Knows M.bases M.parts x
  start : a ∈ H
  directed : DirectedOn (· ≥ ·) H
  up : ∀ x ∈ H, ∀ y, Knows M.bases M.parts y → x ≤ y → y ∈ H
  hit : ∀ n, ∃ y ∈ H, y ∈ M.dense n
  proj : Pair.base '' H = G

structure UnionOf (δ : I) (H : Set (Pair N)) (f : Writer) : Prop where
  below : ∀ y ∈ H, part δ f ≤ y.data
  high : ∀ i < δ, ∃ y ∈ H, i < y.data.top

theorem build (tot : Total P) (g : Generic M G) (sp : Sparse δ D)
    (blank : part (Check.index 0) (fun _ => piece (fun _ => false) 0) ∈ M.parts)
    (o : Live M G D w a) (base : Ladder δ) :
    ∃ H, Lift M G a H ∧ ∃ f : Writer, UnionOf δ H f ∧ ∀ i ∈ D, f i = w i := by
  obtain ⟨p,e⟩ := (M.small.mono g.sub).exists_eq_range ⟨_,o.1⟩
  have hg (n) : p n ∈ G := e.symm ▸ mem_range_self _
  let A := {b : Pair N // Live M G D w b}
  have step (n : ℕ) (x : A) : ∃ y : A, y.val ≤ x.val ∧
      y.val ∈ M.dense n ∧ base.seq n < y.val.data.top ∧ y.val.base ≤ p n := by
    obtain ⟨y,l,s,t⟩ := advance tot g sp x.property n (base.low n) (hg n)
    exact ⟨⟨y,s⟩,l,t⟩
  choose next spec using step
  let v (n : ℕ) := Nat.rec (motive := fun _ => A) ⟨a,o⟩ next n
  let b (n : ℕ) := (v n).val
  have go (n) : b (n+1) ≤ b n ∧ b (n+1) ∈ M.dense n ∧
      base.seq n < (b (n+1)).data.top ∧ (b (n+1)).base ≤ p n := spec n (v n)
  have anti : Antitone b := antitone_nat_of_succ_le (fun n => (go n).1)
  let H := {x | Knows M.bases M.parts x ∧ ∃ n, b n ≤ x}
  have member (n) : b n ∈ H :=
    ⟨⟨g.sub (v n).property.1,(v n).property.2.1⟩,n,le_rfl⟩
  have dir : DirectedOn (· ≥ ·) H := by
    rintro x ⟨_,i,l⟩ y ⟨_,j,k⟩
    exact ⟨_,member (max i j),(anti (le_max_left ..)).trans l,(anti (le_max_right ..)).trans k⟩
  have projection : Pair.base '' H = G := by
    ext u
    constructor
    · rintro ⟨x,⟨m,i,h⟩,rfl⟩
      exact g.up _ (v i).property.1 _ m.1 h.1
    intro uG
    obtain ⟨n,rfl⟩ := mem_range.mp (e ▸ uG)
    -- Projection is cofinal in G. Use the blank fragment for equality.
    let z := Check.index 0
    have low (j : I) : z ≤ j := by
      apply Ordinal.ToType.mk.symm.le_iff_le.mp
      change (Check.index 0).toOrd.val ≤ j.toOrd.val
      rw [Check.index_val (Ordinal.omega_pos _)]
      exact bot_le
    let t := part z (fun _ => piece (fun _ => false) 0)
    have ok : Allows N (p n) t := by
      intro j l h
      obtain ⟨i,lt⟩ := (Check.limit_iff.mpr h).1
      exact ((low i).not_gt (lt.trans_le l)).elim
    refine ⟨⟨p n,t,ok⟩,⟨⟨g.sub uG,blank⟩,n+1,(go n).2.2.2,low _,?_⟩,rfl⟩
    exact fun i h => ((low _).not_gt h).elim
  have high (i) (l : i < δ) : ∃ n, i < (b n).data.top := by
    obtain ⟨n,s⟩ := base.high i l
    exact ⟨n+1,s.trans (go n).2.2.1⟩
  let f : Writer := fun i =>
    if h : i < δ then (b (high i h).choose).data.words i else w i
  have extendsAll (y) (m : y ∈ H) (i) (l : i < y.data.top) : f i = y.data.words i := by
    have k := l.trans (M.low _ m.1.2)
    obtain ⟨x,_,d,r⟩ := dir _ (member (high i k).choose) y m
    simp only [f,dite_eq_left k]
    exact (d.2.2 i (high i k).choose_spec).symm.trans (r.2.2 i l)
  refine ⟨H,⟨fun _ m => m.1,member 0,dir,?_,
    fun n => ⟨_,member (n+1),(go n).2.1⟩,projection⟩,f,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨_,n,l⟩ _ m k
    exact ⟨m,n,l.trans k⟩
  · intro y m
    have l := M.low _ m.1.2
    exact ⟨l.le,fun i k => (read_part _ _ (k.trans l)).trans (extendsAll _ m _ k)⟩
  · intro i l
    obtain ⟨n,k⟩ := high i l
    exact ⟨_,member n,k⟩
  intro i m
  obtain ⟨n,k⟩ := high i (sp.1 m)
  exact (extendsAll _ (member n) _ k).trans ((v n).property.2.2 i m k)

end
end Neutral.ListStep.Prefix
