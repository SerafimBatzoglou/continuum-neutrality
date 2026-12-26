import Neutral.RectName
/-! Branch preservation for every ccc factor with an ω₁-sized
linked cover. Only a single positive decision per binary path
is needed at the common height. -/
namespace Neutral.Split
open Moore Moore.Branches Moore.Fiber Moore.PhiTree Set
open Continuum (CCC Compatible Incompatible)
open scoped Classical
noncomputable section
variable {P D : Type} [Preorder P] [Preorder D]
variable {T : Input P} {p : P} {d : D} {B : D → Decision P}
open Cardinal

def Linked (P : Type) [Preorder P] :=
  ∃ c : P → Level, ∀ q r, c q = c r → Compatible q r

abbrev Bits := ℕ → Bool

def go {A : Type} (a : A) (step : A → Bool → A) (u : Bits) : ℕ → A
  | 0 => a
  | n+1 => step (go a step u n) (u n)

theorem before {A : Type} {a : A} {step : A → Bool → A} {u v : Bits} {n}
    (e : ∀ i < n, u i = v i) : go a step u n = go a step v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [go,go,ih (fun i l => e i (Nat.lt_succ_of_lt l)),e n (Nat.lt_succ_self n)]

theorem few {A : Type} (a : A) (step : A → Bool → A) (n : ℕ) :
    (range (fun u => go a step u n)).Countable := by
  induction n with
  | zero => exact (countable_singleton a).mono fun _ ⟨_,e⟩ => e ▸ rfl
  | succ n ih =>
    apply (ih.biUnion fun x _ => countable_range (step x)).mono
    rintro _ ⟨u,rfl⟩
    exact mem_iUnion₂.mpr ⟨_,⟨u,rfl⟩,u n,rfl⟩

theorem collision (big : ℵ₁ < continuum.{0}) (f : Bits → Level × Level) :
    ∃ u v, u ≠ v ∧ f u = f v := by
  by_contra! h
  have inj : Function.Injective f := fun u v e => Classical.byContradiction fun ne => h u v ne e
  have m := (mk_le_of_injective inj).trans nodes_small
  rw [show #Bits = 𝔠 from by rw [Bits,mk_arrow,mk_bool,mk_nat,lift_id,lift_id,two_power_aleph0]] at m
  exact big.not_ge m

theorem Name.old (N : Name T d p B) (law : TreeLaw T)
    (cl : Closed D) (cc : CCC P) (link : Linked P) (big : ℵ₁ < continuum.{0}) :
    Old T d p B := by
  by_contra new
  let A := ↥(Iic d)
  let a : A := ⟨d,le_rfl⟩
  choose b lb c lc height fork using fun i : A => N.apart law cl cc new i.val i.property
  let step := fun (i : A) (v : Bool) =>
    if v then (⟨c i,(lc i).trans i.property⟩ : A) else ⟨b i,(lb i).trans i.property⟩
  let F (u : Bits) (n : ℕ) := (go a step u n).val
  have dec (u : Bits) : Antitone (F u) := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [F,go,step]
    split
    · exact lc _
    exact lb _
  obtain ⟨j,bound⟩ := common (countable_iUnion fun n => (few a step n).image height)
  have decide (u : Bits) : ∃ v, (∀ n, v ≤ F u n) ∧ ∃ q ≤ p, ∃ x, B v q (j,x) := by
    obtain ⟨e,h⟩ := cl (range (F u)) (range_nonempty _) (countable_range _) (dec u).isChain_range
    have ed : e ≤ d := h _ ⟨0,rfl⟩
    obtain ⟨v,l,q,k,⟨y,x⟩,eq,t⟩ := N.dense _ ed p le_rfl j
    change y = j at eq
    subst y
    exact ⟨v,fun n => l.trans (h _ ⟨n,rfl⟩),q,k,x,t⟩
  choose v below q sub x hit using decide
  obtain ⟨label,good⟩ := link
  obtain ⟨s,t,ne,e⟩ := collision big (fun u => (label (q u),x u))
  obtain ⟨r,rs,rt⟩ := good _ _ (congrArg Prod.fst e)
  have ex : ∃ n, s n ≠ t n := Function.ne_iff.mp ne
  let n := Nat.find ex
  have diff : s n ≠ t n := Nat.find_spec ex
  have same : go a step s n = go a step t n :=
    before fun i l => not_ne_iff.mp (Nat.find_min ex l)
  let i := go a step t n
  have high : height i ≤ j := bound _ (mem_iUnion.mpr ⟨n,_,⟨t,rfl⟩,rfl⟩)
  have u := N.down (show v s ≤ d from below s 0) (sub s) le_rfl rs (hit s)
  have w := N.down (show v t ≤ d from below t 0) (sub t) le_rfl rt (hit t)
  rw [show x s = x t from congrArg Prod.snd e] at u
  have ls := below s (n+1)
  have lt := below t (n+1)
  change v s ≤ (step (go a step s n) (s n)).val at ls
  rw [same] at ls
  change v t ≤ (step i (t n)).val at lt
  cases es : s n <;> cases et : t n <;> simp [es,et] at diff
  · rw [es] at ls
    rw [et] at lt
    exact fork i _ ls _ lt _ (rs.trans (sub s)) _ high u w
  rw [es] at ls
  rw [et] at lt
  exact fork i _ lt _ ls _ (rt.trans (sub t)) _ high w u

end
end Neutral.Split
