import Moore.Template
/-! A one-branch key in the original Moore encoding. The selected
side is a full chain, and the opposite side has empty domain. -/
namespace Neutral.SinglePath
open Moore Moore.Branches Set
noncomputable section

def line (D : Set Level) (h : ∀ x ∈ D, ∀ i : Level, i ≤ x → i ∈ D) : Tree D where
  ht x := x.val
  rel x y := x.val ≤ y.val
  refl _ := le_rfl
  trans u v := le_trans u v
  mono u := u
  pred x i l := ⟨⟨i,h _ x.property i l⟩,l,rfl⟩
  unique _ _ e := Subtype.ext e

def table (r : Word) : Template where
  domain := univ
  tree := line univ fun _ _ _ _ => trivial
  stored _ n d := { _i | d = r n }
  edge _ _ _ := (· ≤ ·)

def path (r : Word) : Branch (table r).tree where
  node i := ⟨i,trivial⟩
  height _ := rfl
  chain h := h

def side (r : Word) (n : ℕ) (d : Bool) : (table r).AlongTree (path r) n d where
  tree := line _ fun _ h _ _ => h
  runs := by
    intro x y
    constructor
    · exact fun l => .inr ⟨x.val,l⟩
    rintro (rfl|⟨_,l⟩)
    · exact le_rfl
    exact l

theorem records (r : Word) : (table r).Records (path r) r := by
  intro n
  have none (x : (table r).along (path r) n (!(r n))) : False := by
    obtain ⟨i,h⟩ := x.property
    exact (Bool.not_eq_self _).mp h
  exact ⟨⟨side r n _,⟨⟨fun i => ⟨i,i,rfl⟩,fun _ => rfl,fun l => l⟩⟩⟩,
    ⟨side r n _,fun _ => 0,fun x => (none x).elim⟩⟩

theorem writes (r : Word) : ∃ p, Tuple.tables.writes (table r).key p r :=
  (table r).certified (records r)

end
end Neutral.SinglePath
