import PaperII.HighPathFresh

/-!
# Separating θ many real names

The history of a later stage decides any bit of a real read at
an earlier stage. Apply the free bit property at the later stage,
and encode both each bit and its complement for ordered separation.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ} {W : Run L}
  {A B C : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}

open Cardinal

def New (W : Run L) (i : Stage θ) (v : ℕ → @Value _ (W i)) :=
  let _ := W i
  let _ := W.before i
  ∀ p : Next L i, ∃ c : Past L i, c ≤ p.1 ∧ ∃ n, ∀ d ≤ c,
    ∃ u ≤ p, ∃ w ≤ p, u.1 ≤ d ∧ w.1 ≤ d ∧ (v n).atCond u ∧ (v n).no.atCond w

def stage (h : W.Valid) (i : Stage θ) (f : ℕ → @Value _ (W i)) (n : ℕ) : @Value _ W.last :=
  let _ := W i
  let _ := W.last
  BooleanTest.pull (Run.stepCut h i).map (f n)

theorem differs (h : W.Valid) {j : Stage θ} (ij : i < j)
    (f : ℕ → @Value _ (W i)) (g : ℕ → @Value _ (W j)) (z : New W j g) :
    let _ := W.last
    ∀ p, ∃ q ≤ p, ∃ n, ((stage h i f n).atCond q ∧ (stage h j g n).no.atCond q) ∨
      ((stage h j g n).atCond q ∧ (stage h i f n).no.atCond q) := by
  let _ := W.last
  let _ := W i
  let _ := W j
  let _ := W.before j
  intro _ p
  obtain ⟨c,_,n,s⟩ := z (p.view j)
  by_cases a : ∃ d ≤ c, (f n).atCond (d.view i)
  · obtain ⟨d,m,t⟩ := a
    obtain ⟨u,_,w,l,_,v,_,no⟩ := s d m
    let q := p.splice w
    refine ⟨q,Run.splice_le h p _ l,n,.inl ⟨?_,?_⟩⟩
    · change (f n).atCond (q.view i)
      rw [Plan.before_splice _ _ ij]
      exact Value.down _ (v i ij) t
    intro r b e
    apply no (r.view j) _ e
    have l := b j trivial
    rwa [Plan.at_splice] at l
  obtain ⟨u,l,w,_,m,_,t,_⟩ := s c le_rfl
  let q := p.splice u
  refine ⟨q,Run.splice_le h p _ l,n,.inr ⟨?_,?_⟩⟩
  · change (g n).atCond (q.view j)
    rwa [Plan.at_splice]
  intro r b e
  have eq : q.cut j = u.1 := congrArg Prod.fst (p.at_splice u)
  have v : r.cut j ≤ u.1 := (Run.cut_le b j).trans_eq eq
  exact a ⟨r.cut j,v.trans m,by rw [Plan.earlier _ ij]; exact e⟩

theorem reals (h : W.Valid) (t : Stage θ ↪ Stage θ)
    (f : ∀ i : Stage θ, ℕ → @Value _ (W (t i))) (s : ∀ i, New W (t i) (f i)) :
    @Moore.Iteration.SeparateReals _ W.last θ := by
  let _ := W.last
  let g (i : Stage θ) := stage h _ (f i)
  have a (p : Whole L) (i j) (n : i ≠ j) :
      ∃ q ≤ p, ∃ k, ((g i k).atCond q ∧ (g j k).no.atCond q) ∨
        ((g j k).atCond q ∧ (g i k).no.atCond q) := by
    rcases (t.injective.ne n).lt_or_gt with l|l
    · exact differs h l (f i) (f j) (s j) p
    obtain ⟨q,b,k,v⟩ := differs h l (f j) (f i) (s i) p
    exact ⟨q,b,k,v.symm⟩
  obtain ⟨e⟩ := (le_def _ _).mp ((mk_le_aleph0 (α := ℕ × Bool)).trans (mk_ord_toType ℵ₀).ge)
  let r (i : Stage θ) (v : ℕ × Bool) := if v.2 then g i v.1 else (g i v.1).no
  refine ⟨fun i => Function.extend e (r i) (fun _ => ⊥),?_⟩
  intro p i j n
  obtain ⟨q,b,k,v⟩ := a p i j n
  rcases v with v|⟨d,u⟩
  · refine ⟨q,b,e (k,true),?_⟩
    simp only [e.injective.extend_apply]
    exact v
  refine ⟨q,b,e (k,false),?_⟩
  simp only [e.injective.extend_apply]
  exact ⟨u,fun t l w => w t le_rfl (Value.down _ l d)⟩

namespace Scheme
open Neutral.Long.Weak (FitsOrder P Input cap labels)

def Adds (g : Scheme θ) :=
  ∀ (i : Stage θ) (O : Preorder (P i)) o v, let _ := O; live (g i O o ⟨.zero,v⟩).action

theorem lower (g : Scheme θ) (h : θ.IsInaccessible) (a : g.Adds) :
    @Moore.Iteration.SeparateReals _ g.run.last θ := by
  let U := Weak.Raw (labels θ)
  let z : U := ⟨.zero,fun _ => ⟨∅,mk_le_aleph0.trans_lt h.aleph0_lt⟩⟩
  have b : #(U × Stage θ) ≤ #(Stage θ) := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' (Weak.names h (Weak.bounded_labels h)) le_rfl).trans_eq
      (mul_eq_self h.aleph0_lt.le)
  have s := (le_def ..).mp b
  let f : U × Stage θ ↪ Stage θ := Classical.choice s
  let t : Stage θ ↪ Stage θ := ⟨fun i => f (z,i),fun _ _ e => congrArg Prod.snd (f.injective e)⟩
  have next (i : Stage θ) : ∃ v, New g.run (t i) v := by
    let j := t i
    let _ := g.run.before j
    let _ := g.run j
    obtain ⟨_,_,⟨o,d⟩,r⟩ := (works (Weak.advances (tests_preservation g.acts) g.single) j).1
    let B := g j (g.run.before j) o (Weak.page j)
    let _ := B.action.order
    obtain ⟨w,k⟩ := d _ r
    have l : live B.action := by
      have e : agenda θ U j = some z := by
        rw [agenda,dite_eq_left s]
        change Option.map Prod.fst (Function.partialInv f (f (z,i))) = _
        rw [Function.partialInv_left f.injective]; rfl
      dsimp only [B,Weak.page]
      rw [e]
      exact a _ _ _ _
    exact Free.reindex B.action.order (g.run j) l (fun x => (x.1,w x.2)) k
      (fun _ _ x => B.action.base x)
  choose v d using next
  exact reals g.valid t v d

theorem initial_adds (θ : K) : Adds (initial θ) := by
  intro i O o v _
  let _ := O
  let _ := (add (P i) (large (P i))).order
  let r := (Weak.enough i).1
  exact live.random r o (age_small i) (tables_small r (add_fits r o))

end Scheme

end
end PaperII.HighPath
