import PaperII.SemiExpand

/-! # Reaching a prescribed filter with further semigenericity tests

Record the filter, rather than one uniform tail. Its set of lower
bounds is one dense request after restricting to the chosen prefix.
-/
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

open Hull (Bounds)
variable {H : Set (Whole L)} {c : Codes L}

def request (W : Run L) (T : MasterTest L) (s : Family (Cell L)) (B : Set (Stage θ))
    (H : Set (Whole L)) := {q | Bounds W B H q ∧ ∀ m ∈ s, T m B q}

def Can (W : Run L) (A B : Set (Stage θ)) (H : Set (Whole L)) (r : Whole L) :=
  ∀ t, Le W A t r → ∃ q, Agree A t q ∧ Bounds W B H q

def Calls (W : Run L) (T : MasterTest L) (c : Codes L) (m : Model L) :=
  (∀ B ∈ spans m, ∀ H ∈ groups m, {q | Bounds W B H q} ∈ groups m) ∧
  ∀ s, c.records s m → ∀ B ∈ spans m, ∀ H ∈ groups m, request W T s B H ∈ groups m

theorem calls (W : Run L) (T : MasterTest L) (c : Codes L) :
    Often (Calls W T c) := by
  have one := visit (si (L := L)) fun B => visit mi fun H =>
    Often.include_one (many (L := L) {q | Bounds W B H q})
  have two := c.visit_records (fun s m => ∀ B ∈ spans m, ∀ H ∈ groups m,
    request W T s B H ∈ groups m) fun s _ =>
    visit si fun B => visit mi fun H => Often.include_one (many (request W T s B H))
  exact one.and two

def Delivered (W : Run L) (T : MasterTest L) (U : Model L) (s : Family (Cell L))
    (A B : Set (Stage θ)) (H : Set (Whole L)) (r : Whole L) :=
  ∃ q, Agree A r q ∧ Bounds W B H q ∧ ordinary W U B q ∧ ∀ m ∈ s, T m B q

theorem Base.deliver (f : Base W T D ok c.records U) (ct : Controls W D U)
    (ha : A ∈ spans U) (hb : B ∈ spans U) (a : Lower A) (b : Lower B) (ab : A ⊆ B)
    (d : B ⊆ D) (he : request W T s B H ∈ groups U) (g : ordinary W U A r)
    (ready : Can W A B H r)
    (has : ∀ t, Le W A t r → ∃ y ∈ request W T s B H, Le W A y t) :
    Delivered W T U s A B H r := by
  obtain ⟨q,e,u,_,hq⟩ := ct.forceTail f.cd ha hb a b ab d he g has
  obtain ⟨v,w,prior⟩ := ready r (Le.self _ _ _)
  refine ⟨q,e,?_,u,?_⟩
  · intro p k
    have l := ((e.symm.le W a).trans (w.le W a)).trans ((prior _ k).sub ab)
    have step (t) (lt : Le W A t q) :
        ∃ z, Le W A z t ∧ ordinary W U B (paste A z q) ∧ Le W B (paste A z q) p := by
      obtain ⟨z,o,y,m,h⟩ := hq t lt
      exact ⟨z,o,ordinary_down u (paste_le (fun i w => f.cd.valid i (d w)) a b (o.trans lt)),
        h.trans (m.1 _ k)⟩
    have cmp := (dense_paste f.cd d a b ab l step).2
    have eq : paste A q q = q := by apply Plan.ext; funext i; simp [paste]
    rwa [eq] at cmp
  intro n j
  apply f.dense
  intro t l
  obtain ⟨z,k,y,m,o⟩ := hq t (l.sub ab)
  have cmp := paste_le (fun i w => f.cd.valid i (d w)) a b k
  have t' := f.cd.paste d a b ((paste_agree A z t).le _ a) (cmp.trans l)
  exact ⟨_,cmp,f.down (m.2 n j) (t'.trans o)⟩

theorem Base.up (f : Base W T D ok c.records U)
    (ct : ∀ m, ok m → Controls W D m) (data : ∀ m, ok m → Calls W T c m)
    {J : Type} [LinearOrder J] [Countable J] [WellFoundedLT J] [OrderBot J]
    {M : J → Model L} (active : Active ok c.records U M ⊥)
    (ha : A ∈ spans (M ⊥)) (hb : B ∈ spans (M ⊥)) (a : Lower A) (b : Lower B)
    (ab : A ⊆ B) (d : B ⊆ D) (k : H ∈ groups (M ⊥)) (g : ordinary W U A r)
    (semi : ∀ m ∈ range M, T m A r) (ready : Can W A B H r) :
    Delivered W T U (range M) A B H r := by
  have e : M '' Ici ⊥ = range M := by simp
  have sub := active.sub ⊥ le_rfl
  have known := (active.known ⊥ le_rfl).1
  rw [e] at known
  refine f.deliver (ct U f.outer) (sub ha) (sub hb) a b ab d
    ((data _ f.outer).2 _ known _ (sub hb) _ (sub k)) g ready ?_
  intro t l
  by_cases same : D ⊆ A
  · obtain rfl := Subset.antisymm ab (d.trans same)
    obtain ⟨y,v,w⟩ := ready _ l
    exact ⟨y,⟨w,fun n j => f.down (semi n j) ((v.symm.le W a).trans l)⟩,v.symm.le W a⟩
  obtain ⟨u,v,N,h⟩ := f.expand active _ ha a ⟨ab.trans d,same⟩ t t
    ⟨ordinary_down g l,Le.self _ _ _,fun _ _ => f.down (semi _ (mem_range_self _)) l⟩
  have n := (h.grows ⊥ le_rfl).1
  have chain := h.active
  have c0 := chain.good ⊥ le_rfl
  have adm := (ct _ c0).project _ (n ha) _ ((data _ c0).1 _ (n hb) _ (n k))
  obtain ⟨p,hp,o,w⟩ := h.fixed _ le_rfl _ adm (admitted W A _)
  obtain ⟨z,y,x⟩ := ready _ (v.trans l)
  have bnd : Bounds W B H p := o.resolve_right (fun bad =>
    bad z x ((y.symm.le W a).trans w))
  obtain ⟨q,eq,⟨cmp,done⟩,_,_⟩ := f.all b d N ⊥ chain (n hb) _ (n ha) a ab p hp u
    ⟨ordinary_down g (v.trans l),w,fun i j => f.via _ (chain.good i j) _ _ (h.fixed i j).master⟩
  refine ⟨q,⟨fun p j => cmp.trans (bnd p j),?_⟩,(eq.symm.le W a).trans v⟩
  rintro _ ⟨i,rfl⟩
  exact (h.grows i bot_le).2 _ _ (done _ ⟨i,bot_le,rfl⟩)

theorem Base.none (f : Base W T D ok c.records U) (ct : Controls W D U)
    (data : Calls W T c U) (ha : A ∈ spans U) (hb : B ∈ spans U)
    (a : Lower A) (b : Lower B) (ab : A ⊆ B) (d : B ⊆ D)
    (k : H ∈ groups U) (g : ordinary W U A r) (ready : Can W A B H r) :
    Delivered W T U ∅ A B H r := by
  have eq : request W T ∅ B H = {q | Bounds W B H q} := by ext; simp [request]
  refine f.deliver ct ha hb a b ab d (eq.symm ▸ data.1 _ hb _ k) g ready ?_
  intro t l
  obtain ⟨q,v,w⟩ := ready _ l
  exact ⟨q,⟨w,by simp⟩,v.symm.le W a⟩

end Outer

end
end PaperII.Towers
