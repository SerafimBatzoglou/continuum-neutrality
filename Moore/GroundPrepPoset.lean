import Moore.GroundArithmetic

/-!
# A concrete preparatory poset

Use countable partial functions into μ. A single coordinate can store
a countable initial-segment guess under CH. The same forcing also gives
the prescribed number of distinct subsets of μ.
-/

namespace Moore.Iteration.Ground.Add

open Cardinal Set Continuum
open Continuum.Iteration.ListName (prod)
open Continuum.Preparation (Enumerates decide_subset)
open scoped Classical
noncomputable section

variable {θ κ : K} {X : Type}

abbrev Poset (κ : K) := A (Index κ × Mu)

theorem chain (ch : (2 ^ ℵ₀ : K) = ℵ₁) : ChainCondition (ℵ_ 2) (A X) := by
  intro f
  obtain ⟨s,large,ok⟩ := A.pairKnaster ch f (mk_ord_toType _).ge
  have two : 1 < #(s : Set (Index (ℵ_ 2))) :=
    one_lt_aleph0.trans_le ((aleph0_le_aleph _).trans large)
  obtain ⟨i,j,ne⟩ := (one_lt_iff_nontrivial.mp two).exists_pair_ne
  exact ⟨i,j,fun e => ne (Subtype.ext e),ok _ i.property _ j.property⟩

theorem size (le : ℵ₁ ≤ κ) (pow : κ ^ ℵ₀ ≤ κ) : #(Poset κ) ≤ κ := by
  let V := Index κ × Mu
  let code (p : A V) : {s : Set (V × Mu) // #s < ℵ₁} :=
    ⟨(fun i => (i,p.val i)) '' p.dom,lt_aleph_one_iff.mpr
      (mk_le_aleph0_iff.mpr ((p.small.image _).to_subtype))⟩
  have inj : Function.Injective code := by
    intro p q eq
    have step {p q : A V} (e : code p = code q) : p ≤ q := by
      have m (x : V) (hx : x ∈ q.dom) : x ∈ p.dom ∧ p.val x = q.val x := by
        have hit : (x,q.val x) ∈ (code p).val := e.symm ▸ (show (x,q.val x) ∈ (code q).val
          from ⟨x,hx,rfl⟩)
        obtain ⟨y,hy,he⟩ := hit
        obtain ⟨rfl,e⟩ := Prod.mk.inj he
        exact ⟨hy,e⟩
      exact ⟨fun x hx => (m x hx).1,fun x hx => (m x hx).2⟩
    exact le_antisymm (step eq) (step eq.symm)
  have inf := aleph0_lt_aleph_one.le.trans le
  have low : #Mu ≤ κ := (mk_ord_toType _).le.trans le
  refine (mk_le_of_injective inj).trans (bounded_sets inf le ?_
    (prod inf (prod inf (mk_ord_toType _).le low) low))
  intro ρ h
  exact (power_le_power_left (aleph0_pos.trans_le inf).ne' (lt_aleph_one_iff.mp h)).trans pow

theorem put (p : A X) (x : X) (new : x ∉ p.dom) (v : Mu) :
    ∃ q ≤ p, q.dom = insert x p.dom ∧ q.val x = v := by
  let g := Function.update p.val x v
  have good : p.Matches g := by
    intro y hy
    exact Function.update_of_ne (fun e : y = x => new (e ▸ hy)) v p.val
  exact ⟨A.make _ (p.small.insert x) g,A.make_le (subset_insert _ _) good,rfl,
    by simp [A.make,g]⟩

def cell (x : X) (R : Mu → Prop) : Value (A X) :=
  readSet {p | x ∈ p.dom ∧ R (p.val x)}

theorem cell_at {p : A X} {x : X} (hx : x ∈ p.dom) (R : Mu → Prop) :
    (cell x R).atCond p ↔ R (p.val x) := by
  constructor
  · intro h
    obtain ⟨q,le,r,⟨hr,yes⟩,l⟩ := h p le_rfl
    exact A.agree ⟨q,l,le⟩ x hr hx ▸ yes
  exact fun yes q le => ⟨q,le_rfl,p,⟨hx,yes⟩,le⟩

def Separate (P : Type) [Preorder P] (κ : K) : Prop :=
  ∃ f : Index κ → Mu → Value P, ∀ p : P, ∀ i j, i ≠ j →
    ∃ q ≤ p, ∃ n, (f i n).atCond q ∧ (f j n).no.atCond q

theorem separate (κ : K) : Separate (Poset κ) κ := by
  have two : 1 < #Mu := (one_lt_aleph0.trans aleph0_lt_aleph_one).trans_eq
    (mk_ord_toType _).symm
  obtain ⟨u,v,ne⟩ := (one_lt_iff_nontrivial.mp two).exists_pair_ne
  refine ⟨fun i n => cell (i,n) (· = u),?_⟩
  intro p i j diff
  obtain ⟨n,hn⟩ := p.bounded
  have new (k : Index κ) : (k,n) ∉ p.dom := fun m => (lt_irrefl n) (hn _ m)
  obtain ⟨r,rp,dom,eq⟩ := put p (i,n) (new i) u
  have fresh : (j,n) ∉ r.dom := by simp [dom,Ne.symm diff,new j]
  obtain ⟨q,qr,d,e⟩ := put r (j,n) fresh v
  have hit : (i,n) ∈ r.dom := dom.symm ▸ mem_insert _ _
  have m : (j,n) ∈ q.dom := d.symm ▸ mem_insert _ _
  refine ⟨q,qr.trans rp,n,(cell_at (qr.1 hit) _).mpr ((qr.2 _ hit).trans eq),?_⟩
  intro s ls hs
  exact ne (((cell_at (ls.1 m) _).mp hs).symm.trans ((ls.2 _ m).trans e))

theorem ch_in (ch : (2 ^ ℵ₀ : K) = ℵ₁) : Enumerates (A X) ℵ₀ ℵ₁ := by
  have sz : #(Set (Index ℵ₀)) ≤ ℵ₁ := by rw [mk_set,mk_ord_toType,ch]
  apply Enumerates.of_small sz (fun s i => Value.const _ (i ∈ s))
  intro f p
  obtain ⟨q,le,s,h⟩ := decide_subset ⟨isRegular_aleph_one,aleph0_lt_aleph_one⟩
    A.shortClosed ((mk_ord_toType _).trans_lt aleph0_lt_aleph_one) f p
  exact ⟨q,le,s,fun i r l => (h i r l).symm⟩

end
end Moore.Iteration.Ground.Add

