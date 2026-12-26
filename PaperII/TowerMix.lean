import PaperII.TowerLetter
import PaperII.TowerSolo

/-!
# Mixing tails above incompatible prefixes

A family of extensions with a common countable bound on the new
supports gives one uniform plan by mixing separately at each letter.
Only incompatibility on the original cut is required.
-/
namespace PaperII.Towers
open Set Neutral.Long HighPath HighPath.Cell Continuum
open Moore.Iteration.Skolem (Often)
open scoped Classical
noncomputable section
variable {θ : Neutral.Long.K} {L : Book θ} {W : Run L}
  {A B C D : Set (Stage θ)} {p q r : Whole L} {i : Stage θ}
  {T : MasterTest L} {ok : Model L → Prop} {K : Knows (Cell L)}

variable {S : Set (Whole L)}

def trim (A : Set (Stage θ)) (p : Whole L) := paste A p (Plan.blank L univ)

theorem trim_le (v : Valid W B) (a : Lower A) (b : Lower B)
    (h : Le W A p q) : Le W B p (trim A q) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    by_cases k : i ∈ A
    · rw [trim,(paste_agree A q (Plan.blank L univ)).view a k]
      exact h i k
    have e : (trim A q).val i = none := ite_eq_right k
    change (W i).le (p.view i) ((trim A q).cut i,(trim A q).val i)
    rw [e]
    exact (v i m).empty (Le.cut (W := W) (p := p) fun j l => ih j l (b _ m l))

def Split (W : Run L) (A : Set (Stage θ)) (S : Set (Whole L)) :=
  ∀ t ∈ S, ∀ u ∈ S, ∀ r, Le W A r t → Le W A r u → t = u

theorem mix_letter (cd : Coded W D) (m : i ∈ D) (d : Iio i ⊆ D) (a : Lower A) (b : A ⊆ Iio i)
    (s : Split W A S) (f : S → Whole L) :
    ∃ u : Letter L i, ∀ t : S, ∀ r : Whole L, Le W A r t.val →
      (W i).le (r.cut i,u) (r.cut i,(f t).val i) := by
  obtain ⟨X,H,c,e⟩ := cd i m
  let _ := W.before i
  let g := fun t : S => (trim A t.val).cut i
  have below {r} {t : S} (h : r ≤ g t) : Le W A r.send t.val :=
    ((of_cut (q := trim A t.val) (by rw [Plan.restore]; exact h)).sub b).trans
      ((paste_agree _ _ _).le W a)
  have single (t u : S) {r} (l : r ≤ g t) (h : r ≤ g u) : t = u :=
    Subtype.ext (s _ t.property _ u.property _ (below l) (below h))
  have anti : (range g).Pairwise Incompatible := by
    rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩ h ⟨r,l,k⟩
    exact h (congrArg g (single t u l k))
  choose k hk using (show ∀ y : range g, ∃ t, g t = y.val from fun y => y.property)
  obtain ⟨x,hx⟩ := combine c _ anti (fun y => (f (k y)).val i)
  refine ⟨x,?_⟩
  intro t r l
  let y : range g := ⟨g t,mem_range_self _⟩
  have eq : k y = t := single _ _ (r := g t) (le_of_eq (hk y).symm) le_rfl
  have z := hx y
  rw [eq] at z
  have lt : r.cut i ≤ y.val :=
    (trim_le (fun j o => cd.valid j (d o)) a (lower_io i) l).cut
  rw [e]
  exact ⟨le_rfl,fun _ h => z.2 _ (h.trans lt)⟩

theorem mix_plans (cd : Coded W D) (d : B ⊆ D) (a : Lower A) (b : Lower B)
    (s : Split W A S) (f : S → Whole L)
    {Z : Set (Stage θ)} (z : Z.Countable) (u : ∀ t, Solo.Restricted A B Z (f t))
    (eq : ∀ t, Agree A t.val (f t)) :
    ∃ q : Whole L, ∀ t : S, ∀ r, Le W A r t.val → Le W B (paste A r q) (f t) := by
  have at_i (i : Stage θ) :
      ∃ x : Letter L i, (i ∉ Z → x = none) ∧
        ∀ t : S, ∀ w : Whole L, i ∈ B → i ∉ A → Le W A w t.val →
          (W i).le (w.cut i,x) (w.cut i,(f t).val i) := by
    by_cases h : i ∈ B ∧ i ∉ A ∧ i ∈ Z
    · obtain ⟨x,hx⟩ := mix_letter cd (d h.1) ((b i h.1).trans d) a
        (before_missing a h.2.1) s f
      exact ⟨x,fun k => (k h.2.2).elim,fun t w _ _ => hx t w⟩
    refine ⟨none,fun _ => rfl,?_⟩
    intro t w m k _
    rw [u t i m k (fun l => h ⟨m,k,l⟩)]
  choose x hx hy using at_i
  let q : Whole L := ⟨x,z.mono (fun j h => Classical.byContradiction fun k => h (hx j k)),subset_univ _⟩
  refine ⟨q,?_⟩
  intro t r l
  let w := paste A r q
  have h : Le W A w t.val := ((paste_agree _ _ _).le W a).trans l
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro m
    by_cases k : i ∈ A
    · exact (h.trans ((eq t).le W a)) i k
    have e : w.val i = x i := ite_eq_right k
    change (W i).le (w.cut i,w.val i) ((f t).cut i,(f t).val i)
    rw [e]
    exact (W i).le_trans _ _ _ (hy i t w m k h)
      ((cd.valid i (d m)).same (Le.cut (W := W) (p := w) fun j n => ih _ n (b _ m n)) _)

theorem over_paste (cd : Coded W D) (d : B ⊆ D) (a : Lower A) (b : Lower B)
    {w u : Whole L} (l : Le W B w (paste A r q)) (e : Le W A u w) :
    Le W B (paste A u w) (paste A u q) := by
  have k := paste_le (fun j m => cd.valid j (d m)) a b e
  have t := cd.paste d a b ((paste_agree A u w).le W a) (k.trans l)
  have f : paste A u (paste A r q) = paste A u q := by
    apply Plan.ext
    funext j
    by_cases h : j ∈ A <;> simp [paste,h]
  rwa [f] at t

theorem dense_paste (cd : Coded W D) (d : B ⊆ D) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) {m : Model L} (prior : Le W A r p)
    (h : ∀ s, Le W A s r → ∃ u, Le W A u s ∧ ordinary W m B (paste A u q) ∧
      Le W B (paste A u q) p) :
    ordinary W m B (paste A r q) ∧ Le W B (paste A r q) p := by
  constructor
  · intro E o t w l
    obtain ⟨u,e,g,_⟩ := h w ((l.sub ab).trans ((paste_agree _ _ _).le W a))
    obtain ⟨x,v,j,y,k,z⟩ := g _ o t _ (over_paste cd d a b l e)
    exact ⟨x,v,j,y,k.trans (paste_le (fun i m => cd.valid i (d m)) a b e),z⟩
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro k
    by_cases y : i ∈ A
    · rw [(paste_agree _ _ _).view a y]
      exact prior i y
    have ib := b i k
    have ai := before_missing a y
    apply cd.regular _ (d k) _ _ (fun j n => ih j n (ib n))
    intro w l
    obtain ⟨u,e,_,z⟩ := h w ((l.sub ai).trans ((paste_agree _ _ _).le W a))
    have t := over_paste cd (ib.trans d) a (lower_io i) l e
    refine ⟨paste A u w,paste_le (fun j m => cd.valid j (d (ib m))) a (lower_io i) e,?_⟩
    have f : (paste A r q).val i = (paste A u q).val i :=
      (ite_eq_right y).trans (ite_eq_right y).symm
    rw [f]
    exact (W i).le_trans _ _ _ ((cd.valid _ (d k)).same t.cut _) (z i k)

theorem individual (cd : Coded W D)
    (h : ∀ i ∈ D, TowerStep (W.before i) (W i)) :
    Individual W (ordinary W) D := by
  refine ((closed W).and ((solo_add cd h).and (Often.all fun _ c => c))).mono ?_
  rintro m ⟨cl,add,cnt⟩ A ha B hb a b l d p k
  let _ := order W A
  let E : Set (Whole L) := {r | ordinary W m A r ∧ Le W A r p}
  obtain ⟨S,sub,anti,maxi⟩ := antichain E
  have s : Split W A S := fun _ g _ u r j t =>
    Classical.byContradiction fun ne => anti g u ne ⟨r,j,t⟩
  have step := Solo.extension cl (B := B) (fun i o => cd.valid i (d o))
    (fun i o => cd.regular i (d o)) b hb (fun i o => add i (d o)) A ha a l
  have at_t (t : S) : ∃ y, Agree A t.val y ∧ ordinary W m B y ∧ Le W B y p ∧
      Solo.Restricted A B (times m) y := by
    have ht := sub t.property
    let tail : Tail W A (plans m) t.val := {
      picks := fun u x => Le W A u t.val ∧ x = p
      down := fun e h => ⟨e.trans h.1,h.2⟩
      single := fun f g => f.2.trans g.2.symm
      known := fun f => f.2.symm ▸ k
      below := fun f => f.2.symm ▸ f.1.trans ht.2
      total := fun u e => ⟨u,Le.self _ _ _,p,e,rfl⟩ }
    obtain ⟨y,f,g,w,z⟩ := step ⟨t.val,ht.1,tail⟩
    exact ⟨y,f,g,w _ _ (Le.self _ _ _) ⟨f.symm.le W a,rfl⟩,z⟩
  choose f hf using at_t
  obtain ⟨q,j⟩ := mix_plans cd d a b s f (cnt.preimage ti)
    (fun t => (hf t).2.2.2) (fun t => (hf t).1)
  refine ⟨q,?_⟩
  intro r vr lr
  have u := vr m (mem_singleton _)
  have g : ordinary W m B (paste A r q) ∧ Le W B (paste A r q) p := by
    apply dense_paste cd d a b l lr
    intro v e
    obtain ⟨t,y,w,o,x⟩ := maxi v ⟨ordinary_down u e,e.trans lr⟩
    have lt := j ⟨t,y⟩ _ x
    exact ⟨w,o,ordinary_down (hf ⟨t,y⟩).2.1 lt,lt.trans (hf ⟨t,y⟩).2.2.1⟩
  exact ⟨by rintro _ rfl; exact g.1,g.2⟩

end
end PaperII.Towers
