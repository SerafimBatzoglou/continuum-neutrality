import PaperII.HighRandomReduce

/-! # Representing every Boolean value on the two-step order -/
namespace PaperII.HighRandom
open Continuum Neutral.Long Set Filter
open scoped Classical
noncomputable section
variable {P Q X Y : Type} [Preorder P] [Preorder Q] {p q r : P}
open Neutral MeasureTheory
open scoped ENNReal
variable {a b c d : Random.Event X} {ε δ : ℝ}
variable {f g : Point P → Random.Event X}


theorem select_local [Nonempty Y] {R : Y → P → Prop}
    (s : ∀ p, ∃ q ≤ p, ∃ y, R y q) (down : ∀ y q p, q ≤ p → R y p → R y q) :
    ∃ n : Mix.Name P Y, ∀ p, ∃ q ≤ p, ∃ y, (n.val y).atCond q ∧ R y q := by
  obtain ⟨B,k,t,d⟩ := antichain {q | ∃ y, R y q}
  choose y h using fun b : B => show ∃ y, R y b.val from k b.property
  obtain ⟨n,w⟩ := HighPath.Named.together (Classical.arbitrary Y) (fun b : B => b.val)
    (fun b c v => Subtype.ext (by_contra fun z => t b.property c.property z v))
    (fun b => Mix.Name.pure (y b))
  refine ⟨n,?_⟩
  intro p
  obtain ⟨q,l,v⟩ := s p
  obtain ⟨b,a,x,j,m⟩ := d q v
  let z : B := ⟨b,a⟩
  exact ⟨x,j.trans l,y z,(w z x m _).mpr rfl,down _ _ _ m (h z)⟩

variable {I : Type} {F : I → Point P → Random.Event X}

theorem essential (t : Local.Traces P) (h : ∀ i, Track (F i)) :
    ∃ f, Track f ∧ (∀ i p, ∀ᶠ G in generic p, F i G ≤ f G) ∧
      ∀ p, ∀ g : Point P → Random.Event X, (∀ i, ∀ᶠ G in generic p, F i G ≤ g G) →
        ∀ᶠ G in generic p, f G ≤ g G := by
  let Y := {s : Set I // s.Countable}
  have : Nonempty Y := ⟨⟨∅,countable_empty⟩⟩
  let all (s : Y) (G : Point P) := ⨆ i : s.val, F i.val G
  let D (s : Y) (p : P) := ∀ i, ∀ᶠ G in generic p, F i G ≤ all s G
  have many (p) : ∃ q ≤ p, ∃ s : Y, D s q := by
    obtain ⟨q,l,S,c,u⟩ := reduce t h p
    exact ⟨q,l,⟨S,c⟩,u⟩
  obtain ⟨n,k⟩ := select_local many (fun _ _ _ l u i => (u i).filter_mono (generic_mono l))
  let f (G : Point P) := all (read n G) G
  refine ⟨f,?_,?_,?_⟩
  · intro ε d p
    obtain ⟨q,l,s,a,_⟩ := k p
    have : Countable s.val := s.property.to_subtype
    have tr : Track (all s) := Track.iSup (F := fun i : s.val => F i.val) (fun i => h i.val)
    obtain ⟨r,b,x,y⟩ := tr ε d q
    refine ⟨r,b.trans l,x,?_⟩
    filter_upwards [read_at (Value.down _ b a),y] with G m w
    rwa [show f G = all s G from congrArg (fun z => all z G) m]
  · intro i p
    apply local_generic
    intro q _
    obtain ⟨r,l,s,a,d⟩ := k q
    refine ⟨r,l,?_⟩
    filter_upwards [read_at a,d i] with G m w
    rwa [show f G = all s G from congrArg (fun z => all z G) m]
  intro p u b
  apply local_generic
  intro q l
  obtain ⟨r,w,s,a,_⟩ := k q
  have : Countable s.val := s.property.to_subtype
  have v (i : s.val) := (b i.val).filter_mono (generic_mono (w.trans l))
  refine ⟨r,w,?_⟩
  filter_upwards [read_at a,eventually_countable_forall.mpr v] with G m d
  rw [show f G = all s G from congrArg (fun z => all z G) m]
  exact iSup_le d

theorem realize (t : Local.Traces P) (v : Value (Cond P X)) :
    ∃ e : Event P X, Represents v e := by
  let I := {x : Cond P X // v.atCond x}
  obtain ⟨f,h,a,b⟩ := essential (F := fun x : I => x.val.view) t fun x => x.val.seen
  obtain ⟨e,k⟩ := h.code
  refine ⟨e,fun x => ⟨fun m => ?_,fun m => ?_⟩⟩
  · filter_upwards [x.view_eq le_rfl,k x.stem,a ⟨x,m⟩ x.stem] with G u y z
    rw [←u,y]
    exact z
  apply Value.regular
  intro y l
  by_contra z
  have gap (w : I) : Incompatible y w.val := by
    rintro ⟨r,i,g⟩
    exact z ⟨r,i,Value.down _ g w.property⟩
  have off (w : I) : ∀ᶠ G in generic y.stem, w.val.view G ≤ (y.view G)ᶜ :=
    (Cond.apart t (gap w) _).mono fun _ h => le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr h).symm
  have u := b _ _ off
  obtain ⟨G,g₁,g₂,g₃,g₄,g₅,g₆⟩ := (u.and ((k y.stem).and ((y.view_eq le_rfl).and
    (y.pos.and ((Cond.event_le l).and (m.filter_mono (generic_mono l.1))))))).exists
  rw [g₃,← g₂] at g₁
  exact g₄ (le_bot_iff.mp ((le_inf le_rfl (g₅.trans (g₆.trans g₁))).trans_eq inf_compl_eq_bot))

end
end PaperII.HighRandom
