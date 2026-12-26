import Moore.PathCode
import Moore.RankGraph

/-!
# The four lookup tables at the six-coordinate addresses

The rank graph occupies slot 31. The key in slot 7 is read at the
rank of each field tuple. Only 0 and 1 are consulted at a bit position.
All tests bind their own tag constants from ω.
-/

namespace Moore.Bounded.LookupCode
open Moore.Syntax Moore.Branches Moore.Reading.Check
open Continuum.FiniteHeight
open Test
noncomputable section

def hit (a b c d e f : ℕ) : Test :=
  exI 60 (.and (.has 31 a [b,c,d,e,f,60]) (.has 7 60 []))

def dom : Test :=
  allI 54 (.iff (.has 27 54 []) (hit 50 54 50 50 50 50))

def ord : Test :=
  allI 54 (allI 55 (.iff (.has 28 54 [55]) (hit 51 54 55 50 50 50)))

def stored (b : ℕ) : Test :=
  allI 57 (.iff (.has 29 54 [56,b,57]) (hit 52 54 56 b 57 50))

def edge (b : ℕ) : Test :=
  allI 57 (allI 58 (.iff (.has 30 54 [56,b,57,58]) (hit 53 54 56 b 57 58)))

def both (p : ℕ → Test) : Test := allI 54 (allN 56 ((p 50).and (p 51)))

def body : Test := dom.and (ord.and ((both stored).and (both edge)))

def check : Test := exN 50 ((zero 50).and (exN 51 ((succ 50 51).and
  (exN 52 ((succ 51 52).and (exN 53 ((succ 52 53).and body)))))))

def appears (G K a b c d e f : H) : Prop :=
  ∃ i, Has G a [b,c,d,e,f,Ranks.atM i] ∧ Has K (Ranks.atM i) []

open Moore.Ranks (atM)

theorem appears_iff {G : H} (h : Ranks.Valid G) (K : H) (t : Tuple.Field) :
    appears G K (atM (Tuple.fields t).1) (atM (Tuple.fields t).2.1)
      (atM (Tuple.fields t).2.2.1) (atM (Tuple.fields t).2.2.2.1)
      (atM (Tuple.fields t).2.2.2.2.1) (atM (Tuple.fields t).2.2.2.2.2) ↔
      Tuple.position t ∈ keyOf K := by
  change (∃ i, Ranks.graph G (Tuple.fields t) i ∧ Has K (atM i) []) ↔ _
  simp only [Ranks.unique h,exists_eq_left']
  exact Path.has_level K (Tuple.position t)

theorem atM_symm (s : Level) : atM (Tuple.mu.symm s) = val s := by simp [atM]

theorem atM_bit (d : Bool) : atM (Tuple.bit d) = num d.toNat := Ranks.atM_nat _

theorem lookup_eq (p q : PathCheck.Lookup) :
    p = q ↔
    (∀ s, p.domain s ↔ q.domain s) ∧
    (∀ s t, p.order s t ↔ q.order s t) ∧
    (∀ s n d x, p.stored s n d x ↔ q.stored s n d x) ∧
    (∀ s n d x y, p.edge s n d x y ↔ q.edge s n d x y) := by
  cases p
  cases q
  simp only [PathCheck.Lookup.mk.injEq,funext_iff,eq_iff_iff]

set_option maxHeartbeats 2000000 in
theorem body_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (h : Ranks.Valid (v 31)) (t₀ : v 50 = num 0) (t₁ : v 51 = num 1)
    (t₂ : v 52 = num 2) (t₃ : v 53 = num 3) :
    body.eval v ↔ Path.lookup v = PathCheck.lookup (keyOf (v 7)) := by
  rw [lookup_eq]
  simp [body,dom,ord,both,stored,edge,hit,allI,allN,exI,Test.eval,Function.update,
    hm,ho,t₀,t₁,t₂,t₃,al,an,Ranks.exM,Path.lookup,Path.fields,PathCheck.lookup,
    Tuple.tables,← appears_iff h,Tuple.fields,atM_symm,atM_bit,Ranks.atM_nat,appears,
    Bool.forall_bool]

theorem check_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (h : Ranks.Valid (v 31)) :
    check.eval v ↔ Path.lookup v = PathCheck.lookup (keyOf (v 7)) := by
  have z (k : ℕ) : (∀ n : ℕ, k ≤ n) ↔ k = 0 := by simpa using zero_iff k
  have s (i j : ℕ) : (i < j ∧ ∀ n, i < n → j ≤ n) ↔ j = i+1 := by simpa using succ_iff i j
  simp [check,zero,succ,leq,allN,exN,Test.eval,Function.update,ho,an,en,num_lt,z,s]
  let u := Function.update (Function.update (Function.update (Function.update v
    50 (num 0)) 51 (num 1)) 52 (num 2)) 53 (num 3)
  rw [body_ok u] <;> simp [u,Path.lookup,Function.update,hm,ho,h]

theorem compiled_ok {α : Type} (slots : ℕ → α) (v : α → H)
    (hm : v (slots 0) = mu) (ho : v (slots 1) = zeroHeight 1)
    (h : Ranks.Valid (v (slots 31))) :
    (check.compile slots).eval mem v ↔
      Path.lookup (v ∘ slots) = PathCheck.lookup (keyOf (v (slots 7))) :=
  (check.compile_ok slots v).trans (check_ok (v ∘ slots) hm ho h)

end
end Moore.Bounded.LookupCode
