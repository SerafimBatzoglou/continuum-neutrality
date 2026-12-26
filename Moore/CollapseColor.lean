import Moore.RelativeColor

/-!
# Finite specialization on a varying residual set

`Thin` asks only for two incompatible tree nodes with compatible prefix
conditions. The finite-color version is obtained by synchronizing one
conflict in a centered family. All required live assertions are local.
-/
namespace Moore.PhiTree.Collapse
open Set Branches Mixed Relative
open Continuum (Compatible)
open scoped Classical
noncomputable section

variable {Q X : Type} [Preorder Q] {T : Tree X} {live : Q → X → Prop}

def Thin (T : Tree X) (live : Q → X → Prop) : Prop :=
  ∀ {I : Type} (q : I → Q) (x : I → X) (b : Q), Big q x b → (∀ i, live (q i) (x i)) →
    ∃ i j, x i ≠ x j ∧ Compatible (q i) (q j) ∧ ¬T.rel (x i) (x j) ∧ ¬T.rel (x j) (x i)

private theorem singleton (cov : Cover Q) (thin : Thin T live)
    {I : Type} {q : I → Q} {b : Q} (x : I → X × ℕ) (big : Big q x b)
    (ok : ∀ i, live (q i) (x i).1) :
    ∃ i j, x i ≠ x j ∧ Compatible (q i) (q j) ∧ ¬Wide.Clash T (x i) (x j) := by
  obtain ⟨n,s,_,g⟩ := cov.thin (fun i => (x i).2) big
  have many := cov.relabel g (fun i => (x i).1) (by
    intro i j _ e
    exact Prod.ext e ((show (x i).2 = n from i.property).trans
      (show (x j).2 = n from j.property).symm))
  obtain ⟨i,j,ne,c,left,right⟩ := thin _ _ s many (fun i => ok i)
  refine ⟨i,j,fun e => ne (congrArg Prod.fst e),c,?_⟩
  rintro (h|h)
  · exact ne h.1
  exact h.2.2.elim left right

variable (cov : Cover Q)
    (down : ∀ {r s : Q} {x : X}, r ≤ s → live s x → live r x) (thin : Thin T live)

include cov down thin

private theorem sync {I : Type} (q : I → Q) (a : I → Color T) {b : Q} (big : Big q id b)
    (ok : ∀ i, ∀ z ∈ (a i).val, live (q i) z.1)
    (r : Finset (X × ℕ)) (root : ∀ i, r ⊆ (a i).val)
    (dis : ∀ i j, i ≠ j → Compatible (q i) (q j) → (a i).val ∩ (a j).val ⊆ r)
    (n : ℕ) (slot : ∀ i, ↥(a i).val ↪ Fin n) :
    ∃ i j, i ≠ j ∧ Compatible (q i) (q j) ∧ Compatible (a i) (a j) := by
  by_contra bad
  have lg : Fiber.Large q b := by
    intro v vb c
    exact big v vb (c.mono (by rintro _ ⟨i,h,rfl⟩; exact h))
  obtain ⟨F,hF,hmax⟩ := Fiber.centered_maximal lg
  let E (z : (X × ℕ) × Fin n) (i : I) (_ : Q) :=
    ∃ w : ↥(a i).val, slot i w = z.2 ∧ w.val ∉ r ∧ Wide.Clash T z.1 w
  let J := {u : I × Q × ((X × ℕ) × Fin n) |
    u.2.1 ≤ b ∧ u.2.1 ≤ q u.1 ∧ u.2.2.1 ∈ (a u.1).val ∧ u.2.2.1 ∉ r ∧
      (u.2.1,E u.2.2) ∈ F}
  let i (j : J) := j.val.1
  let v (j : J) := j.val.2.1
  let z (j : J) := j.val.2.2
  have events : Big v i b := by
    intro s sb cnt
    apply lg s sb
    apply cnt.mono
    rintro k ⟨u,us,uk⟩
    obtain ⟨w,wu,x,hx,e⟩ := Fiber.choose_event hF hmax (us.trans sb)
      E ((↑(a k).val : Set (X × ℕ)) ×ˢ (univ : Set (Fin n)))
      ((a k).val.finite_toSet.prod finite_univ) {k} (countable_singleton _)
      (by
        intro t ne y yu yt
        have co : Compatible (q k) (q t) := ⟨y,yu.trans uk,yt⟩
        have no : ¬Wide.Compatible T univ (a k).val (a t).val := by
          rintro ⟨w,ok,hk,ht⟩
          exact bad ⟨k,t,fun e => ne e.symm,co,⟨⟨w,ok⟩,hk,ht⟩⟩
        obtain ⟨x,hx,w,hw,c⟩ := Wide.clash_of_incompatible (a k).ok (a t).ok no
        exact ⟨y,le_rfl,(x,slot t ⟨w,hw⟩),⟨hx,mem_univ _⟩,⟨w,hw⟩,rfl,
          fun hr => (a k).ok.2 x hx w (root k hr) c,c⟩)
      (fun _ _ _ _ _ h => h)
    have wd := wu.trans (us.trans sb)
    have out : x.1 ∉ r := by
      intro hr
      obtain ⟨t,_,y,_,_,all⟩ := hF {(w,E x)} (finite_singleton _)
        (singleton_subset_iff.mpr e) w wd (by rintro _ rfl; exact le_rfl) ∅ countable_empty
      obtain ⟨a',_,_,c⟩ := all (w,E x) rfl y le_rfl
      exact (a t).ok.2 _ (root t hr) _ a'.property c
    exact ⟨⟨(k,w,x),wd,wu.trans uk,hx.1,out,e⟩,⟨w,wu.trans us,le_rfl⟩,rfl⟩
  have many := cov.relabel events (fun j => (z j).1) (by
    intro j k c eq
    by_contra ne
    have both : Compatible (q (i j)) (q (i k)) :=
      weaken c j.property.2.1 k.property.2.1
    exact j.property.2.2.2.1 (dis _ _ ne both
      (Finset.mem_inter.mpr ⟨j.property.2.2.1,eq.symm ▸
        (show (z k).1 ∈ (a (i k)).val from k.property.2.2.1)⟩)))
  obtain ⟨n',s,_,g⟩ := cov.thin (fun j => (z j).2) many
  obtain ⟨j,k,ne,⟨t,tj,tk⟩,good⟩ := singleton cov thin _ g
    (fun j => down j.val.property.2.1 (ok _ _ j.val.property.2.2.1))
  let H : Fiber.Family I Q := {(v j,E (z j)),(v k,E (z k))}
  have inc : H ⊆ F := by
    rintro _ (rfl|rfl)
    · exact j.val.property.2.2.2.2
    exact k.val.property.2.2.2.2
  let f := Mixed.forks Q T
  let B := f.low (z j).1 ∪ f.low (z k).1
  obtain ⟨u,ut,C,cnt,out⟩ := avoid cov (fun i => (a i).val) r dis
    B ((f.small _).union (f.small _)) t
  have low : u ≤ v j := ut.trans tj
  have both : ∀ x ∈ H, u ≤ x.1 := by
    rintro _ (rfl|rfl)
    · exact low
    exact ut.trans tk
  obtain ⟨l,hl,y,yu,yl,all⟩ := hF H ((finite_singleton _).insert _) inc u
    (low.trans j.val.property.1) both C cnt
  obtain ⟨a',ea,oa,ca⟩ := all (v j,E (z j)) (Or.inl rfl) y le_rfl
  obtain ⟨b',eb,_,cb⟩ := all (v k,E (z k)) (Or.inr rfl) y le_rfl
  have eq : a' = b' := (slot l).injective (ea.trans
    (((show (z j).2 = n' from j.property).trans
      (show (z k).2 = n' from k.property).symm).trans eb.symm))
  subst b'
  have miss := out l hl ⟨y,yu,yl⟩ _ a'.property oa
  have valid (i : I) (x) (hx : x ∈ (a i).val) : Grants T y x x :=
    (a i).ok.2 _ hx _ hx
  exact f.law (valid _ _ j.val.property.2.2.1) (valid _ _ k.val.property.2.2.1)
    (valid l _ a'.property) good ne (fun h => miss (Or.inl h))
    (fun h => miss (Or.inr h)) (fun _ _ g => g ca) (fun _ _ g => g cb)

theorem color {I : Type} (q : I → Q) (a : I → Color T) (b : Q) (big : Big q id b)
    (ok : ∀ i, ∀ z ∈ (a i).val, live (q i) z.1) :
    ∃ i j, i ≠ j ∧ Compatible (q i) (q j) ∧ Compatible (a i) (a j) := by
  obtain ⟨J,f,u,s,r,le,gs,inj,root,dis⟩ := delta cov (fun i => (a i).val) big
  have ge : Big u id s := by
    intro t ts cnt
    apply gs t ts ((cnt.image f).mono ?_)
    rintro _ ⟨i,c,rfl⟩
    exact ⟨i,⟨i,c,rfl⟩,rfl⟩
  obtain ⟨n,v,_,g⟩ := cov.thin (fun i => (a (f i)).val.card) ge
  let V := {i | (a (f i)).val.card = n}
  have grow : Big (fun i : V => u i) id v := by
    intro t tv cnt
    apply g t tv ((cnt.image Subtype.val).mono ?_)
    rintro _ ⟨i,c,rfl⟩
    exact ⟨i,⟨i,c,rfl⟩,rfl⟩
  let slot (i : V) : ↥(a (f i)).val ↪ Fin n :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact i.property)).toEmbedding
  obtain ⟨i,j,ne,c,comp⟩ := sync (live := live) cov @down thin (fun i : V => u i) (fun i => a (f i)) grow
    (fun i z hz => down (le i) (ok _ z hz)) r (fun i => root i)
    (fun i j n => dis _ _ (fun e => n (Subtype.ext e))) n slot
  exact ⟨f i,f j,fun e => ne (Subtype.ext (inj _ _ c e)),weaken c (le i) (le j),comp⟩

end
end Moore.PhiTree.Collapse
