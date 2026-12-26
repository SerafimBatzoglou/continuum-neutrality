import PaperII.HighRandomOutcome

/-! # Prefix parameters in the named random algebra -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}
variable {v w : Value (Cond P X)} {I : Type} (t : Local.Traces P)

def seen (u : Value P) (G : Point P) : Prop := ∃ p ∈ G, u.atCond p

theorem seen_at {u : Value P} (h : u.atCond p) : ∀ᶠ G in generic p, seen u G :=
  (base p).mono fun _ y => ⟨p,y.mem,h⟩

theorem unseen_at {u : Value P} (h : uᶜ.atCond p) : ∀ᶠ G in generic p, ¬ seen u G := by
  filter_upwards [base p] with G b
  rintro ⟨q,y,z⟩
  obtain ⟨r,_,l,k⟩ := b.dir b.mem y
  exact h r l (u.down k z)

theorem located_seen (u : Value P) : Located (seen u) := by
  apply located_iff.mpr
  intro p
  obtain ⟨q,l,k|k⟩ := u.casesAt p
  · exact ⟨q,l,.inl (seen_at k)⟩
  exact ⟨q,l,.inr (unseen_at k)⟩

theorem seen_iff (u : Value P) (p : P) : u.atCond p ↔ ∀ᶠ G in generic p, seen u G := by
  refine ⟨seen_at,fun h => u.regular ?_⟩
  intro q l
  obtain ⟨r,i,k|k⟩ := u.casesAt q
  · exact ⟨r,i,k⟩
  obtain ⟨_,y,z⟩ := ((h.filter_mono (generic_mono (i.trans l))).and (unseen_at k)).exists
  exact (z y).elim

theorem depicts_pull (u : Value P) :
    Depicts (BooleanTest.pull (Cond.proj (X := X)) u) (fun G => if seen u G then ⊤ else ⊥) := by
  refine ⟨((located_seen u).map (fun e => if e then (⊤ : Random.Event X) else ⊥)).track,
    fun a => ?_⟩
  change u.atCond a.stem ↔ _
  rw [seen_iff]
  constructor
  · exact fun m => m.mono fun _ y => by simp [y]
  intro m
  filter_upwards [m,a.pos] with G h y
  by_contra k
  simp [k,y] at h

theorem Located.depicts {h : Point P → Prop} (z : Located h) :
    Depicts (BooleanTest.pull (Cond.proj (X := X)) (force h))
      (fun G => if h G then ⊤ else ⊥) := by
  refine ⟨(z.map (fun e => if e then (⊤ : Random.Event X) else ⊥)).track,fun a => ?_⟩
  change (∀ᶠ G in generic a.stem, h G) ↔ _
  constructor
  · exact fun m => m.mono fun _ y => by simp [y]
  intro m
  filter_upwards [m,a.pos] with G b y
  by_contra k
  simp [k,y] at b

end
end PaperII.HighRandom
