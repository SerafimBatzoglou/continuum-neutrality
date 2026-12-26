import Neutral.StepRule
/-! Extract the relevant fragment of the first model from closure
under the fixed rule. No parameter in the rule depends on the height
or on the eventual prefix generic filter. -/
namespace Neutral.ListStep.Prefix.ModelOf
open Moore Moore.Reading Moore.Iteration.Skolem Set Continuum
open scoped Classical
noncomputable section
variable {P : Type} [Preorder P] {N : Input P} (M : ModelOf N)
open Item (lvl pre pair name request task)

theorem blank : Item.part zeroPart ∈ M.mem :=
  M.closed [] (by simp) (mem_insert _ _)

theorem tasks : task Set.univ ∈ M.mem :=
  M.closed [] (by simp) (Or.inr (mem_singleton _))

theorem top_known {s} (h : Item.part s ∈ M.mem) : lvl s.top ∈ M.mem :=
  M.closed [Item.part s] (by simpa using h) (mem_singleton _)

theorem cut : ∃ δ, AtLimit δ ∧ ∀ i, lvl i ∈ M.mem ↔ i < δ := by
  have inj : Function.Injective (lvl (N := N)) := fun _ _ e => Item.lvl.inj e
  obtain ⟨b,hb⟩ := Reading.bound (M.count.preimage inj)
  obtain ⟨δ,hd,least⟩ := wellFounded_lt.has_min {i | lvl i ∉ M.mem}
    ⟨b,fun m => lt_irrefl _ (hb _ m)⟩
  have init (i j) (m : lvl i ∈ M.mem) (l : j ≤ Tower.next i) : lvl j ∈ M.mem :=
    M.closed [lvl i] (by simpa using m) ⟨j,l.trans_lt (Tower.next_high _),rfl⟩
  have e (i) : lvl i ∈ M.mem ↔ i < δ :=
    ⟨fun x => lt_of_not_ge fun l => hd (init i δ x (l.trans (Tower.next_high _).le)),
      fun l => by_contra fun a => least i a l⟩
  exact ⟨δ,Check.limit_iff.mp ⟨⟨_,(e _).mp (M.top_known M.blank)⟩,
    fun i l => ⟨_,Tower.next_high i,(e _).mp (init i _ ((e _).mpr l) le_rfl)⟩⟩,e⟩

def height := M.cut.choose
theorem limit : AtLimit M.height := M.cut.choose_spec.1
theorem level (i) : lvl i ∈ M.mem ↔ i < M.height := M.cut.choose_spec.2 i

def bases := pre ⁻¹' M.mem
def parts := Item.part ⁻¹' M.mem
def demands := request ⁻¹' M.mem
def names := name ⁻¹' M.mem
def asks := {E | task E ∈ M.mem ∧ Dense E}

theorem small : M.bases.Countable :=
  M.count.preimage (show Function.Injective (pre (N := N)) from fun _ _ e => Item.pre.inj e)

theorem listing : ∃ E : ℕ → Set (Full N), M.asks = range E := by
  have inj : Function.Injective (task (N := N)) := fun _ _ e => Item.task.inj e
  have sm : M.asks.Countable := (M.count.preimage inj).mono fun _ h => h.1
  exact sm.exists_eq_range ⟨Set.univ,M.tasks,fun p => ⟨p,le_rfl,mem_univ _⟩⟩

def E := M.listing.choose
theorem listed (n) : M.E n ∈ M.asks := M.listing.choose_spec.symm ▸ mem_range_self _

theorem sees {x : Pair N} (m : Knows M.bases M.parts x) : pair x ∈ M.mem := by
  obtain ⟨u,k,a,b⟩ := pickedOne (pair (N := N)) (fun y => y.base = x.base ∧ y.data = x.data)
    ⟨x,rfl,rfl⟩
  have eq : u = x := by cases u; cases x; simp_all
  rw [← eq]
  exact M.closed [pre x.base,Item.part x.data] (by simp; exact m) k

theorem knows {x : Pair N} (k : pair x ∈ M.mem) : Knows M.bases M.parts x :=
  ⟨M.closed [pair x] (by simpa using k) (mem_insert _ _),
    M.closed [pair x] (by simpa using k) (Or.inr (mem_insert _ _))⟩

theorem packed {x : Pair N} (k : pair x ∈ M.mem) : pack x ∈ M.names :=
  M.closed [pair x] (by simpa using k) (Or.inr (Or.inr (mem_singleton _)))

def inside : Inside N M.height where
  bases := M.bases
  small := M.small
  parts := M.parts
  low _ h := (M.level _).mp (M.top_known h)
  demands := M.demands
  dense n := Prefix.preimage (M.E n)
  asks n := dense_preimage (M.listed n).2
  request := by
    intro a h n β l
    exact M.closed [pair a,lvl β,task (M.E n)]
      (by simp [M.sees h,M.level,l,(M.listed n).1]) (mem_singleton _)
  bound := by
    intro a h n β l p m u
    obtain ⟨ν,e,v⟩ := pickedOne (lvl (N := N)) _ u
    have pm : pre p ∈ M.mem := m
    exact ⟨ν,(M.level _).mp (M.closed [pair a,lvl β,task (M.E n),pre p]
      (by simp [M.sees h,M.level,l,(M.listed n).1,pm]) e),v⟩
  witness := by
    intro a h n β l p m ν k u lo y
    obtain ⟨b,e,v⟩ := pickedOne pair (Query a β (M.E n) p ν u) y
    have pm : pre p ∈ M.mem := m
    exact ⟨b,M.knows (M.closed [pair a,lvl β,task (M.E n),pre p,lvl ν]
      (by simp [M.sees h,M.level,l,(M.listed n).1,pm,k])
      (mem_biUnion (show u ∈ smallPatterns ν from lo) e)),v⟩

end
end Neutral.ListStep.Prefix.ModelOf
