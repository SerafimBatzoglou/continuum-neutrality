import PaperII.HighRandomParam

/-! # Finite lists for names in the relative random order

For each discrete name the prefix chooses a finite set. At every
generic evaluation the remaining error has volume at most ε. The
alphabet can be uncountable. -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter Neutral
open scoped Classical
noncomputable section
variable {P X Z : Type} [Preorder P] (t : Local.Traces P)
namespace Envelope

variable {ε : ℝ}
include t

theorem cover (m : Mix.Name (Cond P X) Z) (p : P) (d : 0 < ε) :
    ∃ q ≤ p, ∃ s : Finset Z, ∀ᶠ G in generic q,
      vol (part (fun i => val t (m.val i)) s G)ᶜ ≤ ε := by
  let F := fun i => val t (m.val i)
  have tr (i) : Track (F i) := (depicts t _).tracked
  obtain ⟨f,h,b,u⟩ := essential t tr
  have one : (⊤ : Value (Cond P X)) ≤ truth f := by
    intro a _
    apply Value.regular
    intro x _
    obtain ⟨y,l,i,e⟩ := m.total x
    exact ⟨y,l,((Depicts.le t (depicts t (m.val i)) (h.depicts t)).mpr (b i)) y e⟩
  obtain ⟨q,l,S,c,k⟩ := reduce t tr p
  have : Countable S := c.to_subtype
  let H := fun i : S => F i.val
  have full : ∀ᶠ G in generic q, (⨆ i, H i G) = ⊤ := by
    filter_upwards [(Depicts.le t Depicts.top (h.depicts t)).mp one q,
      u q (fun G => ⨆ i, H i G) k] with G a e
    exact top_unique (a.trans e)
  obtain ⟨r,b,A,w⟩ := exhaust (F := H) (fun i => tr i.val) q d
  refine ⟨r,b.trans l,A.image Subtype.val,?_⟩
  filter_upwards [full.filter_mono (generic_mono b),eventually_countable_forall.mpr w] with G x y
  have z : vol (⨆ i, H i G) ≤ vol (part H A G) + ε := by
    rw [vol_finite]
    exact ciSup_le y
  rw [x] at z
  have sub : part H A G ≤ part F (A.image Subtype.val) G :=
    iSup_le fun i => le_iSup (fun j : ↥(A.image Subtype.val) => F j.val G)
      ⟨i.val.val,Finset.mem_image_of_mem _ i.property⟩
  apply le_trans (vol_mono (compl_le_compl sub))
  have eq := vol_diff (⊤ : Random.Event X) (part H A G)
  rw [top_sdiff,top_inf_eq] at eq
  linarith only [z,eq]

structure ListAt (m : Mix.Name (Cond P X) Z) (ε : ℝ) where
  picks : Mix.Name P (Finset Z)
  hit : Value (Cond P X)
  bound : ∀ p, ∀ᶠ G in generic p, vol (val t hit G)ᶜ ≤ ε
  sound : ∀ a : Cond P X, hit.atCond a → ∀ s, (picks.val s).atCond a.stem →
    ∃ b ≤ a, ∃ z ∈ s, (m.val z).atCond b

theorem lists (m : Mix.Name (Cond P X) Z) (d : 0 < ε) : Nonempty (ListAt t m ε) := by
  let F := fun i => val t (m.val i)
  have tr (i) : Track (F i) := (depicts t _).tracked
  let R (s : Finset Z) p := ∀ᶠ G in generic p, vol (part F s G)ᶜ ≤ ε
  obtain ⟨n,c⟩ := select_local (R := R) (fun p => cover t m p d)
    (fun _ _ _ l h => h.filter_mono (generic_mono l))
  let f := fun G => part F (read n G) G
  have h : Track f := by
    intro δ k p
    obtain ⟨q,l,s,a⟩ := n.total p
    obtain ⟨r,b,x,y⟩ := Track.union tr s δ k q
    refine ⟨r,b.trans l,x,?_⟩
    filter_upwards [read_at (Value.down _ b a),y] with G g e
    unfold f
    rwa [g]
  refine ⟨n,truth f,?_,?_⟩
  · intro p
    apply local_generic
    intro q _
    obtain ⟨r,l,s,a,b⟩ := c q
    refine ⟨r,l,?_⟩
    filter_upwards [h.val_eq t r,read_at a,b] with G y u z
    rwa [y,show f G = part F s G from congrArg (fun s => part F s G) u]
  intro a w s k
  have joined : (⨆ i : s, m.val i.val).atCond a := by
    apply (Depicts.some t (fun i : s => depicts t (m.val i.val))).at_iff a |>.mpr
    filter_upwards [read_at k,((h.depicts t).at_iff a).mp w] with G y e
    unfold f at e
    rwa [y] at e
  obtain ⟨b,l,i,g⟩ := (Value.some_at ..).mp joined a le_rfl
  exact ⟨b,l,i.val,i.property,g⟩

end Envelope
end
end PaperII.HighRandom
