import Neutral.Growth
import Neutral.Passage
import Neutral.Dockets
/-! The hypotheses for applying the finite forcing iteration rules
at a single stage. The statements refer to different intermediate
models even within that stage. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}

open Branches Random Compact Ordinal
open PhiTree (TreeLaw Listing Complete Node residual Entries)

def CompactRule (ρ : K) :=
  ∀ R : Compact.Request, ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ ∃ k : Game.Cuts a b c,
    Nonempty (Compact.Condition R k) ∧ FitsOrder (Compact.Condition R k) ρ ∧
    (∀ x, ∀ p : Compact.Condition R k, ∃ q ≤ p, x ∈ (Shard.extract q).F q.top) ∧
    ∀ G : Set (Compact.Condition R k), DirectedOn (· ≥ ·) G →
      (∀ x, ∃ p ∈ G, x ∈ (Shard.extract p).F p.top) →
        Shard.Generic (Shard.extract '' G)

theorem batches {ρ : K} (r : Room ρ) : CompactRule ρ := by
  intro R
  obtain ⟨a,b,c,l,i,j,s,k⟩ := r.cuts
  refine ⟨a,b,c,l,i,j,k,Compact.Condition.inhabited R k,
    r.fits (r.compact k s R) (Compact.Frame.proper R k),Shard.hit,?_⟩
  intro G d h
  constructor
  · rintro _ ⟨p,u,rfl⟩ _ ⟨q,v,rfl⟩
    obtain ⟨t,m,x,y⟩ := d p u q v
    exact ⟨_,mem_image_of_mem _ m,Shard.mono x,Shard.mono y⟩
  intro x
  obtain ⟨p,m,g⟩ := h x
  exact ⟨_,mem_image_of_mem _ m,g⟩

def ListRule (ρ : K) :=
  ∀ (A J : Type), #A < ρ → #J ≤ ℵ₁ → ℵ₁ < Cardinal.continuum.{0} →
    ∀ p : TreeBits J → Prop, Legal (tree p) →
    let T := tree p
    FitsOrder (Split.Stage T A) ρ ∧ ShortClosed ℵ₁ (Split.Stage T A) ∧
      (Nonempty A → Surjects (Split.Stage T A) Level A) ∧
      ∀ (a : Split.Stage T A) b B, Split.Name T a b B →
        ∀ c ≤ a, ∃ d ≤ c, Split.stepHit T B b d

theorem listing {ρ : K} (r : Room ρ) : ListRule ρ := by
  intro A J s t b p h
  obtain ⟨u,m,k,e⟩ := prepare (A := A) t b ((legal _).mp h)
  exact ⟨r.fits (r.listing t s _) u,m,k,fun _ _ _ n => Split.dense e n⟩

def TrialRule (ρ : K) :=
  ∀ (A J : Type) (p : TreeBits J → Prop), Legal (tree p) →
    ∀ G : Set (Split.Stage (tree p) A), DirectedOn (· ≥ ·) G → Split.Hits (tree p) G →
    ∃ (h : TreeLaw (tree p)) (L : Listing (Space J)),
    let X := Trial (residual h L) numberNodes
    Complete (tree p) L ∧ FitsOrder X ρ ∧ CCC X ∧
    (∀ t : X, ∀ x n, ∃ q ≤ t, q ∈ Trial.has x n) ∧
    ∀ D : Set X, Trial.Meets D → Log (tree p)

theorem trials {ρ : K} (r : Room ρ) : TrialRule ρ := by
  intro A J p v G d m
  have e := Split.complete d m
  have h := (legal _).mp v
  obtain ⟨u,l⟩ := finite_stage h e
  exact ⟨h,_,e,r.fits (r.trial h _) u,(round h e).1,l,fun _ g => store_log h e.entries g⟩

structure Components : Prop where
  cohen : ∀ ρ, Room ρ → FitsOrder Start ρ ∧ CCC Start ∧
    Iteration.SecondUncountable Start (ℵ_ 2) ∧ Iteration.SeparateReals Start (ℵ_ 2)
  drop : ∀ ρ, Room ρ → ∀ A : Type, #A < ρ →
    FitsOrder (Split.Collapse A) ρ ∧ (Nonempty A → Surjects (Split.Collapse A) Level A)
  compact : ∀ ρ, Room ρ → CompactRule ρ
  list : ∀ ρ, Room ρ → ListRule ρ
  trials : ∀ ρ, Room ρ → TrialRule ρ

theorem components : Components where
  cohen _ r := ⟨r.fits r.start Jobs.start.2.1,Jobs.start.1,Random.second Jobs.start.1,Jobs.start.2.2⟩
  drop _ r A s := ⟨r.fits (r.collapse s) (closed_proper (directed_closed _)),
    fun _ => Jobs.drops (Function.Embedding.refl A)⟩
  compact _ := batches
  list _ := listing
  trials _ := trials

end
end Neutral.Long.Weak
