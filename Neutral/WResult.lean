import Neutral.NamedJob
/-! Actual stage coverage and preservation for the weak preparation. -/
namespace Neutral.Long.Weak
open Moore Continuum Cardinal Set Jobs
open Moore.Iteration (Surjects positive readSet)
open scoped Classical
noncomputable section
variable {θ : K} {L : Book θ}


variable {t : Tests θ}
abbrev order (t : Tests θ) := iterate (Scheduled t)
abbrev Poset (θ : K) := Whole (labels θ)

theorem valid (pr : Preservation t) (r : Single t) : (order t).Valid :=
  fun i => legal (allowed (works (advances pr r) i))

theorem drops (pr : Preservation t) (r : Single t) : (order t).Drops :=
  fun i => (works (advances pr r) i).2

theorem proper (pr : Preservation t) (r : Single t) :
    @PhiTree.Proper (Poset θ) (order t).last :=
  pr.limit _ fun i _ => allowed (works (advances pr r) i)

abbrev Data := Σ k : Kind, Cells k → Prop

def read {R : Type} [Preorder R] (x : Input R) (G : Set R) : Data :=
  ⟨x.1,fun i => ∃ p ∈ G, (x.2 i).atCond p⟩

theorem read_lift {R S : Type} [Preorder R] [Preorder S] (π : CH.Cut R S)
    (x : Input R) (G : Set S) : read (lift π x) G = read x (π.proj '' G) := by
  refine congrArg (Sigma.mk x.1) ?_
  funext i
  apply propext
  change (∃ p ∈ G, (x.2 i).atCond (π.proj p)) ↔ ∃ r ∈ π.proj '' G, (x.2 i).atCond r
  exact ⟨fun ⟨p,m,h⟩ => ⟨_,mem_image_of_mem _ m,h⟩,
    fun ⟨_,⟨p,m,rfl⟩,h⟩ => ⟨p,m,h⟩⟩

def Assigned (t : Tests θ) (W : Run (labels θ)) :=
  let _ := W.last
  ∀ x : Input (Poset θ), ∃ i, let _ := W.before i
    ∃ A, t.proper i (W.before i) A ∧ t.does i (W.before i) A (page i) ∧
      Represented A (W i) ∧
      ∀ G, read x G = read (page i) ((fun p : Poset θ => p.cut i) '' G)

theorem assigned (h : θ.IsInaccessible) (pr : Preservation t) (r : Single t) :
    Assigned t (order t) := by
  intro x
  let _ := (order t).last
  obtain ⟨i,e⟩ := every h (bounded_labels h) (valid pr r) x
  obtain ⟨A,l,m,d⟩ := (works (advances pr r) i).1
  let _ := (order t).before i
  refine ⟨i,A,l,m,d,fun G => ?_⟩
  rw [← e]
  exact read_lift (Run.initCut (valid pr r) i) (page i) G

def Prepared (t : Tests θ) :=
  let _ := (order t).last
  # (Poset θ) ≤ θ ∧ PhiTree.Proper (Poset θ) ∧ CHDom.Frame (Poset θ) θ ∧
  Target.Effects (Poset θ) θ ∧ Assigned t (order t) ∧
    ∀ κ : K, θ ≤ κ → κ ^ ℵ₀ ≤ κ → Target.OmegaList (Poset θ) κ

theorem result (h : θ.IsInaccessible) (pr : Preservation t) (r : Single t) :
    Prepared t := by
  let _ := (order t).last
  have u := proper pr r
  have b := bounded_labels h
  have tr := Local.of_proper u
  have f := frame (valid pr r) (drops pr r) h b tr
  exact ⟨b.whole h,u,f,Target.effects (Iteration.Ground.Prepared.of_inaccessible h)
    tr f.chain f.second,assigned h pr r,fun _ l k =>
      Target.omegaList tr (h.aleph0_lt.le.trans l) k ((b.whole h).trans l)⟩

end
end Neutral.Long.Weak
