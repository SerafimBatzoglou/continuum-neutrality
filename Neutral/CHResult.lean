import Neutral.CHCarry
/-! Simultaneous B and U at the CH end of the construction. The
external iteration and single-step inputs are precisely Rules. -/
namespace Neutral.CH
open Moore Moore.Reading Continuum Cardinal Set ListStep.Prefix
open scoped Classical
noncomputable section

variable {P R : Type} [Preorder P] [Preorder R] {N : Input P} {M : Input R}
  {b : Logic.Claim} {T : Tests} {W : Run}

theorem project (F : Preorder (P × Letter)) (e : F = Global.order N)
    (π : @Projection R (P × Letter) _ F) (ρ : Projection R P)
    (same : ∀ p, (π.proj p).1 = ρ.proj p) (en : #(Global N) ≤ two)
    (t : TotalProper P) (u : UBool.ExtendsInput ρ M N) : UBool.Serves M := by
  subst F
  let _ := Global.order N
  let g := Global.projection en
  let f : Projection R (Full N) := {
    proj := g.proj ∘ π.proj
    mono := fun {_ _} h => g.mono (π.mono h)
    lift := by
      intro p x l
      obtain ⟨z,d,v⟩ := g.lift _ x l
      obtain ⟨q,k,w⟩ := π.lift p z d
      exact ⟨q,k,(g.mono w).trans v⟩ }
  have eq : UBool.factor f = ρ := by
    have h : (UBool.factor f).proj = ρ.proj := funext same
    generalize UBool.factor f = z at *
    cases z
    cases ρ
    congr
  exact UBool.serves f t.total (eq.symm ▸ u)

theorem Works.literalU (y : Works b T W) (r : Rules b T) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) (o : @CHDom.Frame Whole W.last two) :
    @Boolean.Forces Whole W.last _ Pred.uClaim := by
  let _ := W.last
  apply UBool.literal o
  intro M
  obtain ⟨i,a,p,⟨N,v⟩,u⟩ := pages W y.valid h b o.chain M
  let _ := W.before i
  have e := (y i).2.2 a p N v
  have t := y.prior r i
  let _ := W i
  exact project (W i) e (Run.stepCut y.valid i).map (Run.initCut y.valid i).map
    (fun _ => rfl) (Global.size ch h (Plan.size h _) t.chain N) t.total (u N v)

structure Outcome (P : Type) [Preorder P] [Nonempty P] (b : Logic.Claim) : Prop where
  total : TotalProper P
  frame : CHDom.Frame P two
  cards : Preparation.Uncollapsed P
  cof : ∀ ρ : Cardinal.{0}, ℵ₀ ≤ ρ → ℵ₀ < ρ.ord.cof → Target.CofIn P ρ ρ.ord.cof
  ch : PhiTree.Boolean.continuumEq P ℵ₁ = ⊤
  alm : Boolean.Forces P b
  lists : Boolean.Forces P Pred.uClaim
  literal : Boolean.Forces P (Logic.second b)

theorem result (r : Rules b T) (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (h : (2 : Cardinal.{0}) ^ ℵ₁ = two) :
    @Outcome Whole (iterate b T).last _ b := by
  let y := runs r ch h
  let _ := (iterate b T).last
  obtain ⟨t,c⟩ := y.endOrder r
  obtain ⟨o,z,k,x⟩ := effects t c ch
  have a := y.literalB h o
  have u := y.literalU r ch h o
  exact ⟨t,o,z,k,x,a,u,CHDom.combine o a u⟩

end
end Neutral.CH
