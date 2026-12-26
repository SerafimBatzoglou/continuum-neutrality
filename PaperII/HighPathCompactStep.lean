import PaperII.HighPathArrival

/-!
# The proper compact stage

All cut cofinalities exceed the size of the prefix including the
initial collapse. After scheduling, every final named menu has one
chain of ground nodes, including the Boolean uniform tail guarantees.
-/
namespace PaperII.HighPath
open Neutral.Long Continuum Set
open scoped Classical
noncomputable section
variable {P X Y Z : Type} [Preorder P]

open Moore Moore.Game NamedGame Cardinal Ordinal
open Neutral.Jobs (DeckBits)
variable {ρ θ : Neutral.Long.K} {D R : Type} [Preorder R]

def Answers (R : Type) [Preorder R] (θ : Neutral.Long.K) :=
  ∀ T : Menu.Book R, ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c.card < θ ∧
    ∃ k : Cuts a b c, Nonempty (Strand.Chain (Menu.demand k T))

namespace CompactStage

omit [Preorder P] in
theorem cuts (r : Weak.Room ρ) (s : #P < ρ) :
    ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c.card < ρ ∧ Cuts a b c ∧
      #P < Order.cof a.ToType := by
  let u := large P
  let v := Order.succ u
  let w := Order.succ v
  have hi : ℵ₁ < u := large_left P
  have hj : u < v := Order.lt_succ _
  have hk : v < w := Order.lt_succ _
  have i : ω₁ < u.ord := by rw [← ord_aleph]; exact ord_lt_ord.mpr hi
  have j := ord_lt_ord.mpr hj
  have k := ord_lt_ord.mpr hk
  have ca : Order.cof u.ord.ToType = u := by
    rw [cof_toType,(large_regular P).cof_ord]
  refine ⟨u.ord,v.ord,w.ord,i,j,k,by rw [card_ord]; exact r.next (r.next (large_lt r s)),
    ⟨i.trans (j.trans k),(j.trans k).le,k.le,hi.trans_eq ca.symm,?_,?_⟩,?_⟩
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans hi).le).cof_ord]
    exact hj
  · rw [mk_toType,card_ord,cof_toType,
      (isRegular_succ (aleph0_lt_aleph_one.trans (hi.trans hj)).le).cof_ord]
    exact hk
  rw [ca]
  exact (le_max_right _ _).trans_lt (Order.lt_succ _)

def Binds (v : DeckBits → Value P) (B : Procedure P ρ D) :=
  let _ := B.action.order
  ∀ {R : Type} [Preorder R], Neutral.Local.Traces R →
    ∀ π : Projection R (P × B.alphabet), ∀ T : Menu.Book R,
      (∀ j r, (BitMenu.encode T j).atCond r ↔ (v j).atCond (π.proj r).1) →
      ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c.card < ρ ∧
        ∃ k : Cuts a b c, Nonempty (Strand.Chain (Menu.demand k T))

theorem exists_step (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (v : DeckBits → Value P) : ∃ B : Procedure P ρ D, Binds v B := by
  let A := beginning r o d .compact
  let _ := A.action.order
  have s := A.fits r o
  obtain ⟨a,b,c,m,i,j,u,k,h⟩ := cuts r s.small
  let L := fun f => BooleanTest.pull A.action.projection (v f)
  let S := BitMenu.decode L
  let z := Menu.demand k S
  let G := Strand.block z
  let _ := G.order
  let B := A.append r G (Strand.size z r s.small u) (Strand.good z s.proper h)
  let _ := B.action.order
  refine ⟨B,?_⟩
  intro R O t π T e
  let σ : Projection R (Strand.Duo z) := {
    proj q := (((π.proj q).1,(π.proj q).2.1),(π.proj q).2.2)
    mono _ _ h := π.mono h
    lift q y l := by
      obtain ⟨p,b,c⟩ := π.lift q (y.1.1,y.1.2,y.2) l
      exact ⟨p,b,c⟩ }
  exact ⟨a,b,c,m,i,j,u,k,Strand.solution σ (BitMenu.agree _ T L e) t⟩

def build (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (v : DeckBits → Value P) : Procedure P ρ D := (exists_step r o d v).choose

theorem binds (r : Weak.Room ρ) (o : Weak.FitsOrder P ρ) (d : #D < ρ)
    (v : DeckBits → Value P) : Binds v (build r o d v) := (exists_step r o d v).choose_spec

end CompactStage

def withCompact (g : Scheme θ) : Scheme θ :=
  fun i O o x => match x with
  | ⟨.compact,v⟩ => @CompactStage.build _ O _ _ (Weak.enough i).1 o (age_small i) v
  | ⟨.zero,v⟩ => g i O o ⟨.zero,v⟩
  | ⟨.wide,v⟩ => g i O o ⟨.wide,v⟩

theorem scheduled_menu (g : Scheme θ) (h : θ.IsInaccessible) (i : Stage θ)
    (O : Preorder (Weak.P i)) (o : @Weak.FitsOrder _ O (Weak.cap i))
    (x : @Weak.Input _ O) (T : Menu.Book R) (t : Neutral.Local.Traces R) :
    let _ := O
    let B := withCompact g i O o x
    let _ := B.action.order
    ∀ π : Projection R (Weak.P i × B.alphabet),
      (⟨.compact,BitMenu.encode T⟩ : Weak.Input R) =
        Scheme.pull π (Scheme.pull B.action.projection x) →
      ∃ a b c, ω₁ < a ∧ a < b ∧ b < c ∧ c.card < θ ∧
        ∃ k : Cuts a b c, Nonempty (Strand.Chain (Menu.demand k T)) := by
  let _ := O
  obtain ⟨k,v⟩ := x
  cases k with
  | compact =>
    let B := CompactStage.build (Weak.enough i).1 o (age_small i) v
    let _ := B.action.order
    intro _ _ _ π e
    have eq : BitMenu.encode T = fun j =>
        BooleanTest.pull π (BooleanTest.pull B.action.projection (v j)) :=
      eq_of_heq (Sigma.mk.inj e).2
    have same (j r) : (BitMenu.encode T j).atCond r ↔ (v j).atCond (π.proj r).1 := by
      rw [eq]
      exact Iff.rfl
    obtain ⟨a,b,c,l,m,n,u,z⟩ := CompactStage.binds (Weak.enough i).1 o (age_small i) v t π T same
    exact ⟨a,b,c,l,m,n,u.trans (Weak.width h i),z⟩
  | zero | wide =>
    intro _ _ _ π e
    cases (Sigma.mk.inj e).1

theorem answers (g : Scheme θ) (h : θ.IsInaccessible) :
    @Answers _ (withCompact g).run.last θ := by
  let _ := (withCompact g).run.last
  intro T
  obtain ⟨i,o,π,_,e⟩ := (withCompact g).scheduled h ⟨.compact,BitMenu.encode T⟩
  have tr := Neutral.Local.of_proper ((withCompact g).prepared h).2.1
  exact scheduled_menu g h i _ o _ T tr π e

theorem preparation (g : Scheme θ) (h : θ.IsInaccessible) :
    Weak.Prepared (withCompact g).test ∧
    @Answers _ (withCompact g).run.last θ :=
  ⟨(withCompact g).prepared h,answers g h⟩

end
end PaperII.HighPath
