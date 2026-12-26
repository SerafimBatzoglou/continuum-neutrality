import Moore.RelativeSplit

/-!
Finite specializing conditions over a prefix. The centered family
chooses a conflict for every possible entry, densely on its support.
-/
namespace Moore.Relative
open Set Branches Mixed
open Continuum (Compatible)
open scoped Classical
noncomputable section

variable {Q P I X L : Type} [Preorder Q] [Preorder P] {T : Tree X}
  {q : I → Q} {l : I → L} {b : Q}

theorem singleton (cov : Cover Q) (base : RCC Q P) (one : RCC Q (P × Block.Node T))
    (two : Split T) (p : I → P) (x : I → X × ℕ) (big : Big q x b) :
    ∃ i j, x i ≠ x j ∧ Compatible (q i) (q j) ∧ Compatible (p i) (p j) ∧
      ¬Wide.Clash T (x i) (x j) := by
  obtain ⟨n,s,_,g⟩ := cov.thin (fun i => (x i).2) big
  by_contra bad
  refine split base one two (fun i => p i.val) (fun i => (x i.val).1) g
    (fun _ _ e => congrArg Prod.fst e) ?_
  intro i j ne c a
  have clash : Wide.Clash T (x i) (x j) := by_contra fun d => bad ⟨i,j,ne,c,a,d⟩
  exact (clash.resolve_left (fun m => m.2 ((show (x i).2 = n from i.property).trans
    (show (x j).2 = n from j.property).symm))).imp_right And.right

private theorem sync (cov : Cover Q) (base : RCC Q P) (one : RCC Q (P × Block.Node T))
    (two : Split T) (p : I → P) (a : I → Color T) (big : Big q id b)
    (r : Finset (X × ℕ)) (root : ∀ i, r ⊆ (a i).val)
    (dis : ∀ i j, i ≠ j → Compatible (q i) (q j) → (a i).val ∩ (a j).val ⊆ r)
    (n : ℕ) (slot : ∀ i, ↥(a i).val ↪ Fin n) :
    ∃ i j, i ≠ j ∧ Compatible (q i) (q j) ∧ Compatible (p i) (p j) ∧
      Compatible (a i) (a j) := by
  by_contra bad
  let m := fun i => (q i,p i)
  obtain ⟨d,_,large⟩ := base.large_cone p big
  have lg : Fiber.Large m d := by
    intro v vd c
    exact large v vd (c.mono (by rintro _ ⟨i,h,rfl⟩; exact h))
  obtain ⟨F,hF,hmax⟩ := Fiber.centered_maximal lg
  let E (z : (X × ℕ) × Fin n) (i : I) (_ : Q × P) :=
    ∃ w : ↥(a i).val, slot i w = z.2 ∧ w.val ∉ r ∧ Wide.Clash T z.1 w
  let J := {u : I × (Q × P) × ((X × ℕ) × Fin n) |
    u.2.1 ≤ d ∧ u.2.1 ≤ m u.1 ∧ u.2.2.1 ∈ (a u.1).val ∧ u.2.2.1 ∉ r ∧
      (u.2.1,E u.2.2) ∈ F}
  let i (j : J) := j.val.1
  let v (j : J) := j.val.2.1
  let z (j : J) := j.val.2.2
  have events : Big (fun j => (v j).1) i d.1 := by
    intro s sd cnt
    apply lg (s,d.2) ⟨sd,le_rfl⟩
    apply cnt.mono
    rintro k ⟨u,us,uk⟩
    obtain ⟨w,wu,x,hx,e⟩ := Fiber.choose_event hF hmax
      (us.trans (show (s,d.2) ≤ d from ⟨sd,le_rfl⟩))
      E ((↑(a k).val : Set (X × ℕ)) ×ˢ (univ : Set (Fin n)))
      ((a k).val.finite_toSet.prod finite_univ) {k} (countable_singleton _)
      (by
        intro t ne y yu yt
        have co : Compatible (q k) (q t) :=
          ⟨y.1,yu.1.trans uk.1,yt.1⟩
        have cp : Compatible (p k) (p t) :=
          ⟨y.2,yu.2.trans uk.2,yt.2⟩
        have no : ¬Wide.Compatible T univ (a k).val (a t).val := by
          rintro ⟨w,ok,hk,ht⟩
          exact bad ⟨k,t,fun e => ne e.symm,co,cp,⟨⟨w,ok⟩,hk,ht⟩⟩
        obtain ⟨x,hx,w,hw,c⟩ := Wide.clash_of_incompatible (a k).ok (a t).ok no
        exact ⟨y,le_rfl,(x,slot t ⟨w,hw⟩),⟨hx,mem_univ _⟩,⟨w,hw⟩,rfl,
          fun hr => (a k).ok.2 x hx w (root k hr) c,c⟩)
      (fun _ _ _ _ _ h => h)
    have wd := wu.trans (us.trans (show (s,d.2) ≤ d from ⟨sd,le_rfl⟩))
    have out : x.1 ∉ r := by
      intro hr
      obtain ⟨t,_,y,_,_,all⟩ := hF {(w,E x)} (finite_singleton _)
        (singleton_subset_iff.mpr e) w wd (by rintro _ rfl; exact le_rfl) ∅ countable_empty
      obtain ⟨a',_,_,c⟩ := all (w,E x) rfl y le_rfl
      exact (a t).ok.2 _ (root t hr) _ a'.property c
    exact ⟨⟨(k,w,x),wd,wu.trans uk,hx.1,out,e⟩,⟨w.1,wu.1.trans us.1,le_rfl⟩,rfl⟩
  have many := cov.relabel events (fun j => (z j).1) (by
    intro j k c eq
    by_contra ne
    have both : Compatible (q (i j)) (q (i k)) :=
      weaken c j.property.2.1.1 k.property.2.1.1
    exact j.property.2.2.2.1 (dis _ _ ne both
      (Finset.mem_inter.mpr ⟨j.property.2.2.1,eq.symm ▸
        (show (z k).1 ∈ (a (i k)).val from k.property.2.2.1)⟩)))
  obtain ⟨n',s,_,g⟩ := cov.thin (fun j => (z j).2) many
  obtain ⟨j,k,ne,⟨t,tj,tk⟩,⟨w,wj,wk⟩,ok⟩ :=
    singleton cov base one two (fun j => (v j.val).2) _ g
  let H : Fiber.Family I (Q × P) := {(v j,E (z j)),(v k,E (z k))}
  have inc : H ⊆ F := by
    rintro _ (rfl|rfl)
    · exact j.val.property.2.2.2.2
    exact k.val.property.2.2.2.2
  let f := Mixed.forks (Q × P) T
  let B := f.low (z j).1 ∪ f.low (z k).1
  obtain ⟨u,ut,C,cnt,out⟩ := avoid cov (fun i => (a i).val) r dis
    B ((f.small _).union (f.small _)) t
  have low : (u,w) ≤ v j := ⟨ut.trans tj,wj⟩
  have both : ∀ x ∈ H, (u,w) ≤ x.1 := by
    rintro _ (rfl|rfl)
    · exact low
    exact ⟨ut.trans tk,wk⟩
  obtain ⟨l,hl,y,yu,yl,all⟩ := hF H ((finite_singleton _).insert _) inc (u,w)
    (low.trans j.val.property.1) both C cnt
  obtain ⟨a',ea,oa,ca⟩ := all (v j,E (z j)) (Or.inl rfl) y le_rfl
  obtain ⟨b',eb,_,cb⟩ := all (v k,E (z k)) (Or.inr rfl) y le_rfl
  have eq : a' = b' := (slot l).injective (ea.trans
    (((show (z j).2 = n' from j.property).trans
      (show (z k).2 = n' from k.property).symm).trans eb.symm))
  subst b'
  have miss := out l hl ⟨y.1,yu.1,yl.1⟩ _ a'.property oa
  have valid (i : I) (x) (hx : x ∈ (a i).val) : Grants T y x x :=
    (a i).ok.2 _ hx _ hx
  exact f.law (valid _ _ j.val.property.2.2.1) (valid _ _ k.val.property.2.2.1)
    (valid l _ a'.property) ok ne (fun h => miss (Or.inl h))
    (fun h => miss (Or.inr h)) (fun _ _ g => g ca) (fun _ _ g => g cb)

theorem RCC.color (base : RCC Q P) (cov : Cover Q)
    (one : RCC Q (P × Block.Node T)) (two : Split T) : RCC Q (P × Color T) := by
  intro I L q l a b big
  obtain ⟨J,f,u,s,r,le,gs,inj,root,dis⟩ := delta cov (fun i => (a i).2.val) big
  have ge : Big u id s := by
    intro t ts cnt
    apply gs t ts ((cnt.image (l ∘ f)).mono ?_)
    rintro _ ⟨i,c,rfl⟩
    exact ⟨i,⟨i,c,rfl⟩,rfl⟩
  obtain ⟨n,v,_,g⟩ := cov.thin (fun i => (a (f i)).2.val.card) ge
  let V := {i | (a (f i)).2.val.card = n}
  have grow : Big (fun i : V => u i) id v := by
    intro t tv cnt
    apply g t tv ((cnt.image Subtype.val).mono ?_)
    rintro _ ⟨i,c,rfl⟩
    exact ⟨i,⟨i,c,rfl⟩,rfl⟩
  let slot (i : V) : ↥(a (f i)).2.val ↪ Fin n :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact i.property)).toEmbedding
  obtain ⟨i,j,ne,c,⟨x,xi,xj⟩,⟨y,yi,yj⟩⟩ := sync cov base one two
    (fun i : V => (a (f i)).1) (fun i => (a (f i)).2) grow r (fun i => root i)
    (fun i j n => dis _ _ (fun e => n (Subtype.ext e))) n slot
  exact ⟨f i,f j,fun e => ne (Subtype.ext (inj _ _ c e)),
    weaken c (le i) (le j), (x,y),⟨xi,yi⟩,⟨xj,yj⟩⟩

theorem RCC.forest (base : RCC Q P) (cov : Cover Q) {K : Type} [Countable K]
    {N : K → Type} {S : ∀ k, Tree (N k)}
    (one : ∀ k, RCC Q (P × Block.Node (S k))) (two : ∀ k, Split (S k)) :
    RCC Q (P × Color (Forest.sum S)) := by
  refine RCC.color base cov ?_ (Forest.split two)
  intro I L q l a b g
  let f := fun i => (a i).2.val.1
  obtain ⟨k,v,_,big⟩ := cov.thin f g
  let J := {i | f i = k}
  let x (i : J) : {x : Σ k, N k // x.1 = k} := ⟨(a i).2.val,i.property⟩
  obtain ⟨i,j,ne,c,⟨⟨p,z⟩,⟨pi,zi⟩,⟨pj,zj⟩⟩⟩ := one k _ _
    (fun i : J => ((a i).1,⟨Forest.part S (x i)⟩)) big
  have comp : Comp (S k) (Forest.part S (x i)) (Forest.part S (x j)) :=
    below_common (z := z.val) zi zj
  have d : Comp (Forest.sum S) (a i).2.val (a j).2.val := Forest.proj_comp comp
  refine ⟨i,j,ne,c,?_⟩
  rcases d with h|h
  · exact ⟨(p,(a j).2),⟨pi,h⟩,⟨pj,le_rfl⟩⟩
  exact ⟨(p,(a i).2),⟨pi,le_rfl⟩,⟨pj,h⟩⟩

end
end Moore.Relative
