import Moore.Exact

/-!
A direct reading has the *same* word at every limit of a filtration.
The second definition allows an arbitrary deterministic bit test in A,
in particular the reverse oscillation test of Asperó, Larson and Moore.
-/
namespace Neutral
open Moore Moore.Reading Ordinal Cardinal
noncomputable section

def DirectAt (C : LadderTable) (a b c : Ordinal.{0}) (hc : ω₁ < c) (r : Word) : Prop :=
  ∃ F : Chain c.ToType, (∀ i, InitialMu (F.node i)) ∧
    StrictMono (fun i => otp (F.node i) ω₁) ∧
    ∀ δ, Limit δ → LadderAt C (otp (F.node δ) ω₁) ∧
      ∃ t < δ, ∀ j < δ, t < j →
        ∀ k < height (C (otp (F.node δ) ω₁)) (otp (F.node j) ω₁),
          (oscillation C a b c hc).output (F.node j) (F.node δ) k = some (r k)

def Direct (C : LadderTable) (i : Address) (r : Word) : Prop :=
  let a := i.1.toOrd.val
  let b := i.2.1.toOrd.val
  let c := i.2.2.toOrd.val
  ω₁ < a ∧ a < b ∧ b < c ∧ ∃ hc : ω₁ < c, DirectAt C a b c hc r

theorem direct_unique {C : LadderTable} {i : Address} {r s : Word}
    (h : Direct C i r) (g : Direct C i s) : r = s := by
  obtain ⟨_,_,_,hc,F,hF,mF,aF⟩ := h
  obtain ⟨_,_,_,_,G,hG,mG,aG⟩ := g
  let D := oscillation C i.1.toOrd.val i.2.1.toOrd.val i.2.2.toOrd.val hc
  obtain ⟨δ,_,hδ,e,cof⟩ := F.common_limit G (Ordinal.ToType.mk ⟨0,Ordinal.omega_pos _⟩)
  obtain ⟨l,t,ht,p⟩ := aF δ hδ
  obtain ⟨_,u,hu,q⟩ := aG δ hδ
  rw [← e] at q
  funext k
  have hm : D.ladder (F.node δ) k ∈ F.node δ :=
    (ladder_mem (hF δ) (hF δ) l k).mpr (l.2.1 k)
  obtain ⟨b,hb,hbk⟩ := F.cont δ hδ _ hm
  obtain ⟨j,hj,hj',eq⟩ := cof (max t (max u b)) (max_lt ht (max_lt hu hb))
  obtain ⟨htj,hu'⟩ := max_lt_iff.mp hj'
  obtain ⟨huj,hbj⟩ := max_lt_iff.mp hu'
  have L := (prefix_iff (a := i.1.toOrd.val) (b := i.2.1.toOrd.val) (hc := hc)
    (hF j) (hF δ) (mF hj) l r).mpr (p j hj htj) k (F.mono hbj.le hbk)
  have R := q j hj huj
  rw [← eq] at R
  have K := (prefix_iff (a := i.1.toOrd.val) (b := i.2.1.toOrd.val) (hc := hc)
    (hF j) (hF δ) (mF hj) l s).mpr R k (F.mono hbj.le hbk)
  exact Option.some.inj (L.symm.trans K)

/-- The test includes the cutoff in its ladder component. The bit
function need only be deterministic, with failure represented by none. -/
abbrev TestFamily := LadderTable → (i : Address) → Test i.2.2.toOrd.val.ToType

def A (T : TestFamily) : Prop :=
  ∀ C, GoodLadder C → ∀ g : Key, ∃ i : Address, Reads (T C i) g

theorem A.upper {T : TestFamily} (h : A T) :
    (2 : Cardinal.{0}) ^ ℵ₁ ≤ ℵ_ 2 := by
  obtain ⟨C,hC⟩ := ladder_exists
  choose i read using h C hC
  have inj : Function.Injective i := by
    intro g f e
    exact Reading.unique (e ▸ read g : Reads (T C (i f)) g) (read f)
  have b := mk_le_of_injective inj
  rwa [Key, mk_set, Branches.level_card, address_card] at b

theorem A.eq {T : TestFamily} (h : A T) :
    (2 : Cardinal.{0}) ^ ℵ₁ = ℵ_ 2 := by
  have b := Order.succ_le_of_lt (Cardinal.cantor (ℵ₁ : Cardinal.{0}))
  rw [Cardinal.succ_aleph, one_add_one_eq_two] at b
  exact le_antisymm h.upper b

end
end Neutral
