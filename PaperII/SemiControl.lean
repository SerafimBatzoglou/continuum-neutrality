import PaperII.SemiRelative

/-! # Reflecting a continuation and recovering the outer master

An admitted set contains either a valid continuation or a prefix
that rules out every such continuation. A fixed witness for this
dense request gives a single plan. Ordinary genericity instead gives
a name for a plan. Both suffice for the extension arguments. -/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

namespace Outer
variable {U : Model L} {s : Family (Cell L)} {m : Model L}

variable {E : Set (Whole L)}

def admit (W : Run L) (A : Set (Stage θ)) (E : Set (Whole L)) :=
  {p | p ∈ E ∨ ∀ q ∈ E, ¬ Le W A q p}

theorem admitted (W : Run L) (A : Set (Stage θ)) (E : Set (Whole L)) :
    Dense W A (admit W A E) := by
  intro p
  by_cases h : ∃ q ∈ E, Le W A q p
  · obtain ⟨q,k,w⟩ := h
    exact ⟨q,.inl k,w⟩
  push Not at h
  exact ⟨p,.inr h,Le.self _ _ _⟩

structure Controls (W : Run L) (D : Set (Stage θ)) (m : Model L) : Prop where
  cl : Closed W (plans m) (groups m) (times m) (spans m)
  add : ∀ i ∈ D, i ∈ times m → Add W (plans m) (groups m) i
  combine : ∀ A ∈ spans m, ∀ p ∈ plans m, ∀ y ∈ plans m, paste A p y ∈ plans m
  project : ∀ A ∈ spans m, ∀ E ∈ groups m, admit W A E ∈ groups m

theorem controls (cd : Coded W D) (h : ∀ i ∈ D, Lift (W.before i) (W i)) :
    Often (Controls W D) := by
  have at_i (i : Stage θ) : Often fun m : Model L =>
      i ∈ D → Add W (plans m) (groups m) i := by
    by_cases k : i ∈ D
    · obtain ⟨_,_,c,e⟩ := cd i k
      exact ((linked i).and (pull_rule (li i) (h i k))).mono
        fun _ ⟨l,r⟩ _ => adjoin c e l r
    exact Often.all fun _ _ u => (k u).elim
  have mix := visit (si (L := L)) fun A => visit pi fun p => visit pi fun y =>
    Often.include_one (plan (paste A p y))
  have den := visit (si (L := L)) fun A => visit mi fun E => Often.include_one (many (admit W A E))
  exact ((closed W).and ((visit ti at_i).and (mix.and den))).mono
    fun _ ⟨a,b,c,d⟩ => ⟨a,fun i k j => b i j k,c,d⟩

theorem Controls.run (h : Controls W D m) (cd : Coded W D) (b : Lower B)
    (hb : B ∈ spans m) (d : B ⊆ D) :
    Solo.ExtendIn W (plans m) (groups m) (times m) (spans m) B :=
  Solo.extension h.cl (fun i o => cd.valid i (d o)) (fun i o => cd.regular i (d o))
    b hb (fun i o => h.add i (d o))

theorem Controls.alone (h : Controls W D m) (cd : Coded W D)
    (ha : A ∈ spans m) (hb : B ∈ spans m) (a : Lower A) (b : Lower B) (ab : A ⊆ B)
    (d : B ⊆ D) (hp : p ∈ plans m) (fixed : Fixed W m A r) (l : Le W A r p) :
    ∃ q, Agree A r q ∧ ordinary W m B q ∧ Le W B q p := by
  let tail : Tail W A (plans m) r := {
    picks := fun u x => Le W A u r ∧ x = p
    down := fun e h => ⟨e.trans h.1,h.2⟩
    single := fun f g => f.2.trans g.2.symm
    known := fun f => f.2.symm ▸ hp
    below := fun f => f.2.symm ▸ f.1.trans l
    total := fun u e => ⟨u,Le.self _ _ _,p,e,rfl⟩ }
  obtain ⟨y,f,g,w,_⟩ := h.run cd b hb d A ha a ab ⟨r,fixed.master,tail⟩
  exact ⟨y,f,g,w _ _ (Le.self _ _ _) ⟨f.symm.le W a,rfl⟩⟩

def demands (W : Run L) (T : MasterTest L) (s : Family (Cell L))
    (B : Set (Stage θ)) (p : Whole L) := {q | Over W T s B p q}

theorem Over.below (h : Over W T s B p q) (down : Down W T) (l : Le W B r q) :
    Over W T s B p r := ⟨l.trans h.1,fun _ m => down (h.2 _ m) l⟩

theorem Controls.reflect (h : Controls W D m) (cd : Coded W D) (down : Down W T)
    (ha : A ∈ spans m) (a : Lower A) (b : Lower B) (d : B ⊆ D) (hp : p ∈ plans m)
    (he : demands W T s B p ∈ groups m) (fixed : Fixed W m A r) (g : Loose W T s A B p r) :
    ∃ q ∈ plans m, Agree A p q ∧ Over W T s B p (paste A r q) := by
  obtain ⟨q,j,o⟩ := g
  obtain ⟨y,k,v,l⟩ := fixed _ (h.project A ha _ he) (admitted W A _)
  have u : Over W T s B p y := v.resolve_right (fun n => n q o ((j.symm.le W a).trans l))
  refine ⟨paste A p y,h.combine _ ha _ hp _ k,(paste_agree _ _ _).symm,?_⟩
  have f : paste A r (paste A p y) = paste A r y := by
    apply Plan.ext
    funext j
    by_cases w : j ∈ A <;> simp [paste,w]
  rw [f]
  exact u.below down (paste_le (fun i m => cd.valid i (d m)) a b l)

theorem Controls.forceTail (h : Controls W D m) (cd : Coded W D)
    (ha : A ∈ spans m) (hb : B ∈ spans m) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) (d : B ⊆ D) (he : E ∈ groups m) (g : ordinary W m A r)
    (has : ∀ t, Le W A t r → ∃ y ∈ E, Le W A y t) :
    ∃ q, Agree A r q ∧ ordinary W m B q ∧ Solo.Restricted A B (times m) q ∧
      ∀ t, Le W A t q → ∃ u, Le W A u t ∧ ∃ y ∈ E, Le W B (paste A u q) y := by
  let R (t y : Whole L) := Le W A t y ∧ y ∈ plans m ∧ y ∈ E
  have pick (t) (l : Le W A t r) : ∃ u, Le W A u t ∧ ∃ y, R u y := by
    obtain ⟨z,k,o,v,w,j⟩ := g _ (h.project _ ha _ he) (admitted W A _) _ l
    obtain ⟨y,u,n⟩ := has _ (w.trans l)
    exact ⟨v,w,z,j,k,o.resolve_right (fun bad => bad y u (n.trans j))⟩
  obtain ⟨tail,ok⟩ := thin (R := R)
    (fun l h => ⟨l.trans h.1,h.2⟩) (fun h => h.2.1) (fun h => h.1) pick
  obtain ⟨q,e,u,y,z⟩ := h.run cd b hb d A ha a ab ⟨r,g,tail⟩
  refine ⟨q,e,u,z,?_⟩
  intro t l
  obtain ⟨v,k,p,f⟩ := tail.total t (l.trans (e.symm.le W a))
  exact ⟨v,k,p,(ok v p f).2.2,y _ _ (paste_le (fun i w => cd.valid i (d w)) a b (k.trans l))
    (tail.down ((paste_agree _ _ _).le _ a) f)⟩

theorem Controls.finish (h : Controls W D m) (cd : Coded W D) (down : Down W T)
    (dense : ∀ m B p, (∀ v, Le W B v p → ∃ t, Le W B t v ∧ T m B t) → T m B p)
    (ha : A ∈ spans m) (hb : B ∈ spans m) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) (d : B ⊆ D) (he : demands W T s B p ∈ groups m)
    (g : ordinary W m A r) (prior : Le W A r p)
    (has : ∀ t, Le W A t r → ∃ u, Le W A u t ∧ Loose W T s A B p u) :
    Full W T m s A B p r := by
  obtain ⟨q,e,u,z,hq⟩ := h.forceTail cd ha hb a b ab d he g (by
    intro t l
    obtain ⟨v,k,y,f,o⟩ := has t l
    exact ⟨y,o,(f.symm.le _ a).trans k⟩)
  have ok (t) (l : Le W A t q) :
      ∃ v, Le W A v t ∧ Over W T s B p (paste A v q) := by
    obtain ⟨v,k,y,o,w⟩ := hq t l
    exact ⟨v,k,Over.below o down w⟩
  refine ⟨q,e,⟨?_,?_⟩,u,z⟩
  · have step (t) (l : Le W A t q) :
        ∃ v, Le W A v t ∧ ordinary W m B (paste A v q) ∧ Le W B (paste A v q) p := by
      obtain ⟨v,k,y⟩ := ok t l
      exact ⟨v,k,ordinary_down u (paste_le (fun i w => cd.valid i (d w)) a b (k.trans l)),y.1⟩
    have cmp := (dense_paste cd d a b ab ((e.symm.le _ a).trans prior) step).2
    have eq : paste A q q = q := by apply Plan.ext; funext i; simp [paste]
    rwa [eq] at cmp
  intro n j
  apply dense
  intro t l
  obtain ⟨v,k,y⟩ := ok t (l.sub ab)
  have cmp := paste_le (fun i w => cd.valid i (d w)) a b k
  have t' := cd.paste d a b ((paste_agree A v t).le _ a) (cmp.trans l)
  exact ⟨_,cmp,down (y.2 n j) t'⟩

end Outer

end
end PaperII.Towers
