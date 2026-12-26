import PaperII.BCodeGuard

/-! # The finite words and countable diagrams as relations on small tuples -/
namespace Neutral.BCode
open Moore Moore.Syntax Moore.Reading Moore.Reading.Check Moore.Bounded Moore.Bounded.Test
open Neutral.ACode Ordinal Set Continuum.FiniteHeight
open scoped Classical
noncomputable section

variable {a b c : O} {F : Chain c.ToType} {R : Graphs c} {ν δ : I}
  {C : LadderTable} {z : Word}

def Numbers (a b : O) {c : O} (R : Graphs c) (z : Word) (δ ν : I)
    (J : ℕ → I → Prop) (X : ℕ → c.ToType → Prop) : Prop :=
  Limit ν ∧ (∃ d, R.mu ν d ∧ δ < d) ∧ Total J ∧ Total X ∧
  (∀ n i, J n i → i < ν) ∧
  (∀ n m : ℕ, n < m → ∀ i l, J n i → J m l → i < l) ∧
  (∀ i < ν, ∃ n j, J n j ∧ i < j) ∧
  (∀ x ∈ R.node ν, ∃ i, X i x) ∧
  (∀ i x, X i x → x ∈ R.node ν) ∧
  (∀ x, X 0 x → x.toOrd.val = ω₁) ∧ (∀ x, X 1 x → x.toOrd.val = a) ∧
  (∀ x, X 2 x → x.toOrd.val = b) ∧
  (∀ i n x y, X i x → X n y → (x < y ↔ z (Nat.pair i (n+n)) = true)) ∧
  ∀ i n x j, X i x → J n j → (x ∈ R.node j ↔ z (Nat.pair i (n+n+1)) = true)

theorem numbers_iff (h : RepresentsChain a b R F) (j : ℕ → I) (x : ℕ → c.ToType) :
    Numbers a b R z δ ν (fun n i => j n = i) (fun n u => x n = u) ↔
      Diagram a b F z δ ν j x := by
  simp [Numbers,h.2.1,h.2.2,Total]
  constructor
  · rintro ⟨u,v,w,m,co,li,all,mu,f,s,l,r⟩
    exact ⟨u,v,w,fun i k => m i k,co,⟨li,all⟩,mu,f,s,l,r⟩
  · intro d
    exact ⟨d.lim,d.high,d.below,fun _ _ hlt => d.inc hlt,d.cofinal,d.covered.1,d.covered.2,
      d.mu,d.first,d.second,d.lt,d.row⟩

def label (hc : c < ω_ 2) (t : H) (d : I) (n : ℕ) (x : c.ToType) : Prop :=
  (Repr.levels.prod (Repr.naturals.prod (Repr.points hc))).memRel t (d,n,x)

theorem label_onto (hc : c < ω_ 2) (X : I → ℕ → c.ToType → Prop) :
    ∃ t, label hc t = X := by
  obtain ⟨t,h⟩ := (Repr.levels.prod (Repr.naturals.prod (Repr.points hc))).represent
    (fun u => X u.1 u.2.1 u.2.2)
  exact ⟨t,funext fun i => funext fun n => funext fun x => propext (h (i,n,x))⟩

def Draw (a b : O) {c : O} (R : Graphs c) (hc : c < ω_ 2) (z : Stream) (q t : H) : Prop :=
  ∀ δ, Limit δ → ∃ ν, Numbers a b R (z δ) δ ν (tableOf q δ) (label hc t δ)

theorem draw_iff (h : RepresentsChain a b R F) (hc : c < ω_ 2) (z : Stream) :
    (∃ q t, Draw a b R hc z q t) ↔
      ∀ δ, AtLimit δ → ∃ ν j x, Diagram a b F (z δ) δ ν j x := by
  constructor
  · rintro ⟨q,t,r⟩ δ hδ
    obtain ⟨ν,u⟩ := r δ (limit_iff.mpr hδ)
    obtain ⟨j,hj⟩ := total_eq u.2.2.1
    obtain ⟨x,hx⟩ := total_eq u.2.2.2.1
    rw [show tableOf q δ = _ from funext fun n => funext fun i => propext (hj n i),
        show label hc t δ = _ from funext fun n => funext fun y => propext (hx n y)] at u
    exact ⟨ν,j,x,(numbers_iff h j x).mp u⟩
  · intro u
    have ex (δ : I) : ∃ (ν : I) (j : ℕ → I) (x : ℕ → c.ToType),
        Limit δ → Diagram a b F (z δ) δ ν j x := by
      by_cases hδ : Limit δ
      · obtain ⟨ν,j,x,w⟩ := u δ (limit_iff.mp hδ)
        exact ⟨ν,j,x,fun _ => w⟩
      · exact ⟨δ,fun _ => δ,fun _ => embedCut
          (h.1.cuts.1.trans (h.1.cuts.2.1.trans h.1.cuts.2.2)) δ,fun l => (hδ l).elim⟩
    choose ν j x w using ex
    obtain ⟨q,hq⟩ := table_onto (fun δ n i => j δ n = i)
    obtain ⟨t,ht⟩ := label_onto hc (fun δ n y => x δ n = y)
    refine ⟨q,t,fun δ l => ⟨ν δ,?_⟩⟩
    rw [hq,ht]
    exact (numbers_iff h (j δ) (x δ)).mpr (w δ l)

def Letters (v : Env) : Prop :=
  ∀ d : I, Limit d →
    (∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i : I, Pred.Entry (v 5) d n i →
      ∀ l : ℕ, tableOf (v 20) i l i → ∀ k : ℕ, k < l →
        (tableOf (v 21) i k i ↔ tableOf (v 22) d k d)) ∧
    (∀ k : ℕ, ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ i : I, Pred.Entry (v 5) d n i →
      ∀ l : ℕ, tableOf (v 20) i l i → k < l)

def writing : Test := allI 50 (.imp (lim 50) (.and Pred.tailBit Pred.diverge))

set_option maxHeartbeats 1500000 in
theorem writing_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    writing.eval v ↔ Letters v := by
  simp [writing,lim,Pred.tailBit,Pred.diverge,Pred.along,Pred.value,look,Pred.cell,leq,
    allN,exN,allI,exI,Test.eval,Function.update,hm,ho,al,an,el,en,look_ok,num_lt,val_lt,
    Letters,Pred.Entry,Limit]

theorem letters_iff {v : Env} {len : I → ℕ}
    (g : GoodLadder C) (e : tableOf (v 5) = table C) (l : Pred.Length (v 20) len) :
    Letters v ↔ ∀ d, AtLimit d → Writes
      (Pred.word len (Pred.data (v 21)) ∘ Pred.ladder_seq C d) (Pred.data (v 22) d) := by
  apply forall_congr'
  intro d
  rw [limit_iff]
  apply forall_congr'
  intro hd
  unfold Pred.Length at l
  simp only [Pred.entry_iff e (Pred.ladderSeq_ok g hd _),l,forall_eq]
  simp only [Pred.data_true,← Bool.eq_iff_iff,Writes,Agrees,Function.comp_apply,
    Pred.word,Fin.forall_iff]

theorem read_response (v : Env) (g : GoodLadder C) (e : tableOf (v 5) = table C)
    (h : RepresentsChain a b R F) (hc : c < ω_ 2) :
    ((∃ len, Pred.Length (v 20) len) ∧ Letters v ∧
      Draw a b R hc (Pred.data (v 22)) (v 23) (v 24)) →
    ∃ f, Responds C a b F f := by
  rintro ⟨⟨len,l⟩,r,d⟩
  have hw := (letters_iff g e l).mp r
  have hd := (draw_iff h hc _).mp ⟨_,_,d⟩
  exact ⟨_, fun δ hδ => ⟨_,hw δ hδ,hd δ hδ⟩⟩

theorem encode_response (h : RepresentsChain a b R F) (hc : c < ω_ 2)
    {f : Writer} (r : Responds C a b F f) :
    ∃ len b₀ b₁ b₂ q t, Pred.Length b₀ len ∧ Pred.word len (Pred.data b₁) = f ∧
      (∀ δ, AtLimit δ → Writes (f ∘ Pred.ladder_seq C δ) (Pred.data b₂ δ)) ∧
      Draw a b R hc (Pred.data b₂) q t := by
  have aux (δ : I) : ∃ z, AtLimit δ → Writes (f ∘ Pred.ladder_seq C δ) z ∧
      ∃ ν j x, Diagram a b F z δ ν j x := by
    by_cases hδ : AtLimit δ
    · obtain ⟨z,hz⟩ := r δ hδ
      exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => false,fun w => (hδ w).elim⟩
  choose z hz using aux
  obtain ⟨len,bits,hf⟩ := Pred.word_onto f
  obtain ⟨b₀,l⟩ := Pred.length_onto len
  obtain ⟨b₁,rfl⟩ := Pred.data_onto bits
  obtain ⟨b₂,rfl⟩ := Pred.data_onto z
  obtain ⟨q,t,d⟩ := (draw_iff h hc (Pred.data b₂)).mpr (fun δ l => (hz δ l).2)
  exact ⟨len,b₀,b₁,b₂,q,t,l,hf,fun δ l => (hz δ l).1,d⟩

end
end Neutral.BCode
