import PaperII.CHFirstPile

/-! # The common terminal letter

All prior tests persist by end extension. For a fixed prefix condition,
only one of the countably many guesses needs to be correct locally.
-/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

variable {Y : Set c.ToType} {f : ℕ → Stem a b c} {s : Stem a b c} {w : Word}
    {C : LadderTable}

theorem Cap.passes (H : Cap f Y w s) (A : Pile f Y)
    (h : ∃ k : ℕ, ∀ n ≥ k, ∀ i, (f n).top < i → i ≤ (f (n+1)).top →
      ACode.Pass C a b ((f (n+1)).node i) Y w) :
    ∃ t < s.top, ∀ j < s.top, t < j → ACode.Pass C a b (s.node j) Y w := by
  obtain ⟨k,l⟩ := h
  refine ⟨_,H.top k,?_⟩
  intro j hj kj
  have hi : {n : ℕ | j ≤ (f n).top}.Nonempty := by
    obtain ⟨n,v⟩ := H.cof _ hj
    exact ⟨n,v.le⟩
  obtain ⟨n,v,m⟩ := wellFounded_lt.has_min _ hi
  have kn : k < n := lt_of_not_ge fun g => kj.not_ge
    (le_trans (show j ≤ (f n).top from v) (A.decr g).1)
  cases n with
  | zero => exact (Nat.not_lt_zero _ kn).elim
  | succ n =>
    have low : (f n).top < j := lt_of_not_ge fun g => m n g (Nat.lt_succ_self _)
    unfold Stem.node
    rw [(H.extends_all _).2 _ v]
    exact l n (Nat.le_of_lt_succ kn) j low v

variable {D : Input P} {K : Cuts a b c} {S : Set (World e)} {G : Set P}

theorem Cap.active (H : Cap f Y w s) {r : P}
    (h : ∀ n, ((D.task K).active (some (f n))).atCond r)
    (k : ∀ p ≤ r, ∃ q ≤ p, ∃ C g, D.Locked q a b Y C ∧ D.Knows q (ACode.cut Y) g ∧
      ALM.presents w g (ACode.cut Y) ∧
      ∃ t < s.top, ∀ j < s.top, t < j → ACode.Pass C a b (s.node j) Y w) :
    ((D.task K).active (some s)).atCond r := by
  apply ((D.task K).active_at ..).mpr
  intro δ l d
  rcases eq_or_lt_of_le l with rfl|g
  · intro p l
    obtain ⟨q,m,C,g,t⟩ := k p l
    refine ⟨q,m,C,g,?_⟩
    have y : (s.rows s.top).node = Y := H.node
    simp only [y,H.word]
    exact t
  obtain ⟨n,g⟩ := H.cof _ g
  rw [(D.task K).local_test _ s.rows (f n).rows
    (fun i hi => (H.extends_all n).2 _ (hi.trans g.le))]
  exact ((D.task K).active_at ..).mp (h n) δ g.le d

def Predict (D : Input P) (m : Marks e) (S : Set (World e)) : Prop :=
  ∀ G, Generic S G → ∃ k, ∀ p, (∀ q ∈ G, p ≤ q) → D.Knows p (ACode.cut (m.points S)) k

theorem predict_often (D : Input P) : Often (Predict D m) := by
  let B (i : I) := {q | (D.key i).atCond q ∨ (D.key i)ᶜ.atCond q}
  have h := Marks.visit_mu m T.cuts.toCuts fun i =>
    Often.include_one (before (Q := Fiber e) (B i))
  refine (h.and (initial_often m)).mono ?_
  rintro S ⟨v,g⟩ G a
  refine ⟨{i | ∃ q ∈ G, (D.key i).atCond q},?_⟩
  intro p l i hi
  have u : i ∈ (T.cuts.dom (m.points S)).mu := by
    apply (g.2 _ ((up_val T.cuts.mu.le i).trans_lt i.toOrd.property)).mpr
    rw [up_val]
    exact (show i.toOrd.val < (ACode.cut (m.points S)).toOrd.val from
      ToType.mk.symm.strictMono hi).trans_eq (Check.index_val g.1)
  obtain ⟨q,b,k⟩ := a.hits _ (v _ u) (fun p => (D.key i).casesAt p)
  intro r z
  constructor
  · intro y
    exact ⟨q,b,k.resolve_right (fun f => f r (z.trans (l _ b)) y)⟩
  rintro ⟨s,c,y⟩
  exact Value.down _ (z.trans (l _ c)) y

end
end PaperII.CHFirst
