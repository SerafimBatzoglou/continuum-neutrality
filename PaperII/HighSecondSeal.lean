import PaperII.HighSecondPrep

/-! # Sealing all countably many requests

The abstract family of dense sets may include side-condition requests.
Each response stores its actual preparation coordinate and a product
diagram. Only the finite test at the current letter is consulted.
-/
namespace PaperII.HighSecond.Seal
open Moore.Branches Set
open scoped Classical
noncomputable section
variable {X Y : Type} [Preorder Y] {I : Type*}

def Meets (D : Prep X Y → Board X → Prop) (p : Prep X Y) (h : Request X)
    (q : Prep X Y) :=
  ∃ r t, q ≤ r ∧ D r t ∧ h.image (Request.fill p.tree) ⊆ t.data ∧ Answered p.tree q.tree t

/-- Density at arbitrary valid pairs suffices for the finite test. -/
theorem answer {b : Finset (X × Bool)} {D : Prep X Y → Board X → Prop}
    (den : ∀ p s, p.Sees b s → ∃ r ≤ p, ∃ t ≤ s, r.Sees b t ∧ D r t)
    (p : Prep X Y) {h : Request X} (rd : Request.Ready p.tree b h)
    (ok : Request.Legal p.tree h) :
    ∃ q ≤ p, Exact p.tree q.tree ∧ Meets D p h q := by
  obtain ⟨s,e⟩ := ok
  obtain ⟨w,l,_,gt⟩ := p.grow (b.image Prod.fst) first
  have fs := rd.fit l.2 (fun i m => (gt i m).1) e
  obtain ⟨r,rw,t,ts,fr,d⟩ := den w s fs
  obtain ⟨q,j,k,a⟩ := Prep.reply (rw.trans l) fr
  exact ⟨q,j.trans (rw.trans l),k,r,t,j,d,by rw [← e];exact ts,a⟩

structure Hull (D : I → Prep X Y → Board X → Prop)
    (b : Finset (X × Bool)) (P : Set (Prep X Y)) (δ : Level) : Prop where
  count : P.Countable
  lim : Order.IsSuccLimit δ
  low : ∀ p ∈ P, ∀ i : X × Bool, i.1 ∈ b.image Prod.fst → (p.tree i).len < δ
  up : ∀ p ∈ P, ∀ j < δ, ∃ q ∈ P, q ≤ p ∧ Exact p.tree q.tree ∧
    ∀ i : X × Bool, i.1 ∈ b.image Prod.fst → j < (q.tree i).len
  respond : ∀ j p, p ∈ P → ∀ h, Request.Ready p.tree b h → Request.Legal p.tree h →
    ∃ q ∈ P, q ≤ p ∧ Exact p.tree q.tree ∧ Meets (D j) p h q

variable {D : I → Prep X Y → Board X → Prop} {b : Finset (X × Bool)}
  {P : Set (Prep X Y)} {δ : Level}

theorem repeats (U : Type*) [Countable U] [Nonempty U] :
    ∃ f : ℕ → U, ∀ i k, ∃ n ≥ k, f n = i := by
  obtain ⟨v,hv⟩ := (countable_univ (α := U)).exists_eq_range univ_nonempty
  refine ⟨fun n => v (Nat.unpair n).1,?_⟩
  intro i k
  obtain ⟨n,rfl⟩ := (show i ∈ range v by rw [← hv]; exact mem_univ _)
  exact ⟨Nat.pair n k,Nat.right_le_pair _ _,by simp⟩

theorem Hull.seal [Countable I] (h : Hull D b P δ)
    (closed : Prep.Closed Y) (p : Prep X Y) (mem : p ∈ P) :
    ∃ q ≤ p, ∀ r ≤ q, ∀ s, r.Sees b s → ∀ j,
      ∃ u t, r ≤ u ∧ D j u t ∧ Continuum.Compatible s t := by
  let W := ⋃ p ∈ P, {w | Request.Ready p.tree b w}
  have cnt : W.Countable := h.count.biUnion fun p _ => Request.few p.tree b
  let A := (Iio δ) ⊕ (I × W)
  let _ := cnt.to_subtype
  let _ := (initial_countable δ).to_subtype
  have first_lt : first < δ := lt_of_le_of_ne (first_le _)
    (fun e => h.lim.not_isMin (e ▸ (show IsMin first from fun _ _ => first_le _)))
  let _ : Nonempty A := ⟨.inl ⟨first,first_lt⟩⟩
  obtain ⟨f,hf⟩ := repeats A
  let goal (a : A) (x y : P) := match a with
    | .inl j => ∀ i : X × Bool, i.1 ∈ b.image Prod.fst → j.val < (y.val.tree i).len
    | .inr (j,w) => Request.Ready x.val.tree b w.val → Request.Legal x.val.tree w.val →
        Meets (D j) x.val w.val y.val
  have step (a : A) (x : P) :
      ∃ y : P, y.val ≤ x.val ∧ Exact x.val.tree y.val.tree ∧ goal a x y := by
    cases a with
    | inl j =>
      obtain ⟨y,m,l,k,g⟩ := h.up _ x.property _ j.property
      exact ⟨⟨y,m⟩,l,k,g⟩
    | inr t =>
      by_cases good : Request.Ready x.val.tree b t.2.val ∧ Request.Legal x.val.tree t.2.val
      · obtain ⟨y,m,l,k,g⟩ := h.respond t.1 _ x.property _ good.1 good.2
        exact ⟨⟨y,m⟩,l,k,fun _ _ => g⟩
      exact ⟨x,le_rfl,fun _ => Twig.Same.refl _,fun a b => (good ⟨a,b⟩).elim⟩
  choose next le ex done using step
  let a : ℕ → P := Nat.rec ⟨p,mem⟩ (fun n x => next (f n) x)
  let z (k) := (a k).val
  have anti : Antitone z := antitone_nat_of_succ_le fun k => le _ _
  have exact' (k n) (l : k ≤ n) : Exact (z k).tree (z n).tree := by
    induction n, l using Nat.le_induction with
    | base => exact fun _ => Twig.Same.refl _
    | succ n _ ih => exact fun i => (ih i).trans (ex (f n) (a n) i)
  have full (i : X × Bool) (mi : i.1 ∈ b.image Prod.fst) (j) (hj : j < δ) :
      ∃ k, j ≤ ((z k).tree i).len := by
    obtain ⟨k,_,e⟩ := hf (.inl ⟨j,hj⟩) 0
    have g : goal (f k) (a k) (a (k+1)) := done _ _
    rw [e] at g
    exact ⟨k+1,(g i mi).le⟩
  obtain ⟨q,l,fusion⟩ := Prep.fuse closed h.lim anti exact'
    (fun i mi k => h.low _ (a k).property i mi) full
  refine ⟨q,l 0,?_⟩
  intro r rq s seen j
  obtain ⟨n,w,rd,line⟩ := fusion.project rq.2 seen.1 seen.2
  have mw : w ∈ W := mem_iUnion₂.mpr ⟨_,(a n).property,rd⟩
  obtain ⟨k,nk,e⟩ := hf (.inr (j,⟨w,mw⟩)) n
  have g : goal (f k) (a k) (a (k+1)) := done _ _
  rw [e] at g
  have ready := rd.lower (exact' _ _ nk).extend
  obtain ⟨u,t,v,d,sub,yes⟩ := g ready ((line k).legal ready)
  exact ⟨u,t,rq.trans ((l (k+1)).trans v),d,(line (k+1)).compatible ready
    (exact' _ _ (Nat.le_succ k)) sub yes⟩

end
end PaperII.HighSecond.Seal
