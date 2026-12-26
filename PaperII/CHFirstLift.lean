import PaperII.CHFirstTerminal

/-! # Lifting a fixed countable filter before choosing its master -/
namespace PaperII.CHFirst
open Moore Moore.Reading Moore.Game Neutral Neutral.Long Neutral.ListStep.Prefix
open Continuum Ordinal Cardinal Set
open scoped Classical
noncomputable section
variable {P E : Type} [Preorder P] {a b c : O}
    {T : Task P a b c} (e : Mix.Coding T.system E)
open HighPath.Tag (past next before after)
open HighPath (visit)
open Moore.Iteration.Skolem (Often)
open Game.Forced
variable {e} (m : Marks e)

open Neutral.ListStep
variable {S : Set (World e)} {G : Set P}

def Rich (S : Set (World e)) : Prop :=
  ∀ u : Fiber e, HighPath.Tag.next u ∈ S → ∀ d ∈ Model.asks S,
    ∃ v, v ≤ u ∧ v ∈ d ∧ HighPath.Tag.next v ∈ S

theorem rich_often : Often (Rich (e := e)) := by
  have h (u : Fiber e) := visit_ask (e := e)
    (R := fun d S => ∃ v, v ≤ u ∧ v ∈ d ∧ HighPath.Tag.next v ∈ S) (fun d a => by
      obtain ⟨v,l,g⟩ := a u
      exact (Often.include_one (HighPath.Tag.next v)).mono fun _ b => ⟨v,l,g,b⟩)
  exact (visit (show Function.Injective (HighPath.Tag.next (P := P) (Q := Fiber e))
    from fun _ _ l => HighPath.Tag.next.inj l) h).mono fun _ k u m d g => k u m d g.1 g.2

def Above (S : Set (World e)) (u : Fiber e) (master : P → Prop) : Prop :=
  ∃ H, Towers.Meets (inferInstance : Preorder (Fiber e)) (HighPath.Tag.next ⁻¹' S)
    (after ⁻¹' S) H ∧ u ∈ H ∧
    ∃ letter : Option E, ∀ r, master r → ∀ y ∈ H, (show Fiber e from (r,letter)) ≤ y

theorem no_master (M : Model m S) (h : Rich S) {u : Fiber e} (hu : HighPath.Tag.next u ∈ S)
    {master : P → Prop} (k : ¬∃ r, master r) : Above S u master := by
  obtain ⟨d,g⟩ := M.listing
  let A := {y : Fiber e // HighPath.Tag.next y ∈ S}
  have step (n : ℕ) (x : A) : ∃ y : A, y.val ≤ x.val ∧ y.val ∈ d n := by
    obtain ⟨y,l,v,w⟩ := h x.val x.property (d n) (g.symm ▸ mem_range_self n)
    exact ⟨⟨y,w⟩,l,v⟩
  choose next' h using step
  let f (n : ℕ) := Nat.rec (motive := fun _ => A) ⟨u,hu⟩ next' n
  have down : Antitone (fun n => (f n).val) := antitone_nat_of_succ_le fun n => (h n _).1
  let H := {x : Fiber e | HighPath.Tag.next x ∈ S ∧ ∃ n, (f n).val ≤ x}
  refine ⟨H,⟨fun _ b => b.1,?_,?_,?_⟩,⟨hu,0,le_rfl⟩,none,fun r b => (k ⟨r,b⟩).elim⟩
  · rintro x ⟨_,i,l⟩ y ⟨_,j,g⟩
    exact ⟨(f (max i j)).val,⟨(f _).property,max i j,le_rfl⟩,
      (down (le_max_left i j)).trans l,(down (le_max_right i j)).trans g⟩
  · rintro x ⟨_,i,l⟩ y a g
    exact ⟨a,i,l.trans g⟩
  intro D a b
  obtain ⟨n,rfl⟩ := show D ∈ range d from g ▸ (show D ∈ Model.asks S from ⟨a,b⟩)
  exact ⟨(f (n+1)).val,⟨(f (n+1)).property,n+1,le_rfl⟩,(h n _).2⟩

def Captures (D : Input P) (a b : O) {c : O} (Y : Set c.ToType) (master : P → Prop) :=
  ∃ (ι : Type) (_ : Countable ι) (C : ι → LadderTable), Game.Cuts.Ladders a b Y C ∧
    ∀ r, master r → ∀ p ≤ r, ∃ q ≤ p, ∃ i, D.Locked q a b Y (C i)

variable {D : Input P} {K : Cuts a b c} {e' : Mix.Coding (D.task K).system E}
    {m' : Marks e'} {S' : Set (World e')}

theorem lift (M : Model m' S') (rich : Rich S') (h : Predict D m' S')
    (g : Generic S' G) {u : Fiber e'} (hu : HighPath.Tag.next u ∈ S') (bu : u.base ∈ G)
    {master : P → Prop}
    (cap : Captures D a b (m'.points S') master) :
    Above S' u (fun r => (∀ p ∈ G, r ≤ p) ∧ master r) := by
  by_cases l : ∃ r, (∀ p ∈ G, r ≤ p) ∧ master r
  · obtain ⟨r,lb,_⟩ := l
    obtain ⟨ι,cnt,C,hl,pick⟩ := cap
    obtain ⟨k,key⟩ := h G g
    obtain ⟨w,code⟩ := code_exists k (ACode.cut (m'.points S'))
    obtain ⟨F,R⟩ := M.run g hu bu lb hl w
    obtain ⟨H,b,z,v⟩ := R.filter
    have A := R.pile m' M
    obtain ⟨s,o⟩ := A.cap K w
    refine ⟨H,b,z,Step.letter e' s,?_⟩
    rintro p ⟨lower,sem⟩ y hy
    have ok : ((D.task K).active (some s)).atCond p := by
      apply o.active (fun n => Value.down _ (lower _ (R.base n)) (F n).ok)
      intro q l
      obtain ⟨t,k',i,f⟩ := pick p sem q l
      exact ⟨t,k',C i,k,f,(key p lower).down (k'.trans l),code,o.passes A (R.pass i)⟩
    obtain ⟨n,g⟩ := v y hy
    exact ((Step.pack_le e' (x := ⟨p,s,ok⟩)).mpr
      ⟨lower _ (R.base n),o.extends_all n⟩).trans g
  exact no_master m' M rich hu l

end
end PaperII.CHFirst
