import Moore.LadderCode
import Moore.PathGraphs

/-!
# Compiling the path and both side trees into bounded tests

Slots 21–26 hold the six witness graphs in the order used by PathCheck.
Slots 27–30 hold the four lookup relations. A bit in a stored or edge
tuple is coded by the von Neumann natural 0 for false and 1 for true.
Slot 6 is the real. Verification against the key in slot 7 is separate.
-/

namespace Moore.Bounded.Path

open Moore.Syntax Moore.Branches
open Continuum.FiniteHeight
open Test

noncomputable section

def witness (v : Env) : PathCheck.Witness :=
  ⟨v 21,v 22,v 23,v 24,v 25,v 26⟩

def fields (dom ord store edge : H) : PathCheck.Lookup where
  domain s := Has dom (val s) []
  order s t := Has ord (val s) [val t]
  stored s n d x := Has store (val s) [num n,num d.toNat,val x]
  edge s n d x y := Has edge (val s) [num n,num d.toNat,val x,val y]

def lookup (v : Env) : PathCheck.Lookup := fields (v 27) (v 28) (v 29) (v 30)

abbrev Binary := ℕ → ℕ → Test

def order (dom : ℕ → Test) (edge : Binary) (x y : ℕ) : Test :=
  .and (dom x) (.and (dom y) (.or (.eq x y) (edge x y)))

def valid (r h : Binary) : Test :=
  let dom := allI 53 (allI 54 ((r 53 54).imp ((r 53 53).and (r 54 54))))
  let full := allI 53 ((r 53 53).imp (exI 54 (h 53 54)))
  let func := allI 53 (allI 54 (allI 55 ((r 53 53).imp
    ((h 53 54).imp ((h 53 55).imp (.eq 54 55))))))
  let trans := allI 53 (allI 54 (allI 55 ((r 53 54).imp ((r 54 55).imp (r 53 55)))))
  let mono := allI 53 (allI 54 (allI 55 (allI 56 ((r 53 54).imp
    ((h 53 55).imp ((h 54 56).imp (leq 55 56)))))))
  let pred := allI 53 (allI 54 (allI 55 ((r 53 53).imp
    ((h 53 55).imp ((leq 54 55).imp (exI 56 ((r 56 53).and (h 56 54))))))))
  let uniq := allI 53 (allI 54 (allI 55 (allI 56 ((r 53 55).imp
    ((r 54 55).imp ((h 53 56).imp ((h 54 56).imp (.eq 53 54))))))))
  dom.and (full.and (func.and (trans.and (mono.and (pred.and uniq)))))

def path (r h : Binary) (p : ℕ → Test) : Test :=
  .and (valid r h) (.and
    (allI 53 ((p 53).imp (allI 54 ((p 54).imp ((r 53 54).or (r 54 53))))))
    (allI 53 (exI 54 ((p 54).and (h 54 53)))))

def special (r h f : Binary) : Test :=
  .and (valid r h) (.and
    (allI 53 ((r 53 53).imp (exN 54 (f 53 54))))
    (allI 53 (allI 54 (allN 55 ((r 53 54).imp
      ((f 53 55).imp ((f 54 55).imp (.eq 53 54))))))))

def main : Test :=
  path (order (fun s => .has 27 s []) (fun s t => .has 28 s [t]))
    (fun x i => .has 21 x [i]) (fun s => .has 22 s [])

def along (d : ℕ) : Binary :=
  order (fun x => exI 57 (.and (.has 22 57 []) (.has 29 57 [50,d,x])))
    (fun x y => exI 57 (.and (.has 22 57 []) (.has 30 57 [50,d,x,y])))

def positive : Test :=
  path (along 51) (fun x i => .has 23 50 [x,i]) (fun x => .has 25 50 [x])

def negative : Test :=
  special (along 52) (fun x i => .has 24 50 [x,i]) (fun x m => .has 26 50 [x,m])

def orientation : Test :=
  let bit := Test.has 6 50 []
  .and (bit.imp ((zero 52).and (succ 52 51))) (bit.neg.imp ((zero 51).and (succ 51 52)))

def sides : Test := allN 50 (exN 51 (exN 52 (orientation.and (positive.and negative))))

def check : Test := main.and sides

open Moore.Reading.Check (Repr)
local infixr:60 " ⊗ᵣ " => Repr.prod
local notation "Iᵣ" => Repr.levels
local notation "Nᵣ" => Repr.naturals

theorem has_level (z : H) (i : Level) : Has z (val i) [] ↔ Repr.levels.memRel z i := by
  rw [mem_repr]
  rfl

theorem has_num (z : H) (n : ℕ) : Has z (num n) [] ↔ PathCheck.bits z n := by
  rw [PathCheck.bits,mem_repr]
  rfl

theorem has_levels (z : H) (i j : Level) :
    Has z (val i) [val j] ↔ (Iᵣ ⊗ᵣ Iᵣ).memRel z (i,j) := by
  rw [mem_repr]
  rfl

theorem has_branch (z : H) (n : ℕ) (i : Level) :
    Has z (num n) [val i] ↔ (Nᵣ ⊗ᵣ Iᵣ).memRel z (n,i) := by
  rw [mem_repr]
  rfl

theorem has_height (z : H) (n : ℕ) (i j : Level) :
    Has z (num n) [val i,val j] ↔ (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).memRel z (n,i,j) := by
  rw [mem_repr]
  rfl

theorem has_color (z : H) (n m : ℕ) (i : Level) :
    Has z (num n) [val i,num m] ↔ (Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Nᵣ).memRel z (n,i,m) := by
  rw [mem_repr]
  rfl

set_option maxHeartbeats 1500000 in
theorem main_ok (v : Env) (hm : v 0 = mu) :
    main.eval v ↔ PathCheck.PathTest {s | (lookup v).domain s} (lookup v).order
      (witness v).graphs.height (witness v).graphs.path := by
  simp [main,path,valid,order,leq,allI,exI,Test.eval,Function.update,hm,al,el,val_lt,
    val_inj.eq_iff,PathCheck.PathTest,PathCheck.Row,Chart.Valid,PathCheck.orderOn,
    lookup,fields,witness,PathCheck.Witness.graphs,has_level,has_levels]

set_option maxHeartbeats 2500000 in
theorem positive_ok (v : Env) (hm : v 0 = mu) (n : ℕ) (d : Bool)
    (hn : v 50 = num n) (hd : v 51 = num d.toNat) :
    positive.eval v ↔ PathCheck.PathTest
      ((lookup v).nodes (witness v).graphs.path n d)
      ((lookup v).edges (witness v).graphs.path n d)
      ((witness v).graphs.pos n) ((witness v).graphs.branch n) := by
  simp [positive,along,path,valid,order,leq,allI,exI,Test.eval,Function.update,
    hm,hn,hd,al,el,val_lt,val_inj.eq_iff,PathCheck.PathTest,PathCheck.Row,
    Chart.Valid,PathCheck.orderOn,PathCheck.Lookup.nodes,PathCheck.Lookup.edges,
    lookup,fields,witness,PathCheck.Witness.graphs,has_level,has_branch,has_height]

set_option maxHeartbeats 2500000 in
theorem negative_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) (n : ℕ) (d : Bool)
    (hn : v 50 = num n) (hd : v 52 = num d.toNat) :
    negative.eval v ↔ PathCheck.SpecialTest
      ((lookup v).nodes (witness v).graphs.path n d)
      ((lookup v).edges (witness v).graphs.path n d)
      ((witness v).graphs.neg n) ((witness v).graphs.color n) := by
  simp [negative,along,special,valid,order,leq,allI,exI,allN,exN,Test.eval,Function.update,
    hm,ho,hn,hd,al,el,an,en,val_lt,val_inj.eq_iff,PathCheck.SpecialTest,PathCheck.Paint,
    Chart.Valid,PathCheck.orderOn,PathCheck.Lookup.nodes,PathCheck.Lookup.edges,
    lookup,fields,witness,PathCheck.Witness.graphs,has_level,has_color,has_height]

def push (v : Env) (n a b : ℕ) : Env :=
  Function.update (Function.update (Function.update v 50 (num n)) 51 (num a)) 52 (num b)

def rightBits (P : Prop) (a b : ℕ) := (P → b = 0 ∧ a = b+1) ∧ (¬P → a = 0 ∧ b = a+1)

theorem orientation_ok (v : Env) (ho : v 1 = zeroHeight 1) (n a b : ℕ) :
    orientation.eval (push v n a b) ↔ rightBits (PathCheck.bits (v 6) n) a b := by
  have z (k : ℕ) : (∀ n : ℕ, k ≤ n) ↔ k = 0 := by simpa using zero_iff k
  have s (i j : ℕ) : (i < j ∧ ∀ n, i < n → j ≤ n) ↔ j = i+1 := by simpa using succ_iff i j
  simp [orientation,zero,succ,leq,allN,Test.eval,push,Function.update,ho,an,
    has_num,num_lt,rightBits,z,s]

theorem chosen_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) (n : ℕ) (d : Bool) :
    (positive.and negative).eval (push v n d.toNat (!d).toNat) ↔
      (witness v).graphs.Side (lookup v) n d := by
  let u := push v n d.toNat (!d).toNat
  have u0 : u 0 = mu := by simp [u,push,Function.update,hm]
  have u1 : u 1 = zeroHeight 1 := by simp [u,push,Function.update,ho]
  have un : u 50 = num n := by simp [u,push,Function.update]
  have ud : u 51 = num d.toNat := by simp [u,push,Function.update]
  have uf : u 52 = num (!d).toNat := by simp [u,push]
  have eu : lookup u = lookup v := by simp [u,push,Function.update,lookup]
  have ew : witness u = witness v := by simp [u,push,Function.update,witness]
  change positive.eval u ∧ negative.eval u ↔ _
  rw [positive_ok u u0 n d un ud,negative_ok u u0 u1 n (!d) un uf,eu,ew]
  rfl

theorem sides_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    sides.eval v ↔ ∀ n,
      (PathCheck.bits (v 6) n → (witness v).graphs.Side (lookup v) n true) ∧
      (¬PathCheck.bits (v 6) n → (witness v).graphs.Side (lookup v) n false) := by
  classical
  have step : sides.eval v ↔ ∀ n, ∃ a b, orientation.eval (push v n a b) ∧
      (positive.and negative).eval (push v n a b) := by
    unfold sides allN exN
    rw [Test.eval,ho,an]
    apply forall_congr'
    intro n
    rw [Test.eval,Function.update_of_ne (by decide : 1 ≠ 50),ho,en]
    apply exists_congr
    intro a
    rw [Test.eval,Function.update_of_ne (by decide : 1 ≠ 51),
      Function.update_of_ne (by decide : 1 ≠ 50),ho,en]
    apply exists_congr
    intro b
    rw [Test.eval]
    rfl
  rw [step]
  apply forall_congr'
  intro n
  constructor
  · rintro ⟨a,b,o,m⟩
    have g := (orientation_ok v ho n a b).mp o
    constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := g.1 h
      exact (chosen_ok v hm ho n true).mp m
    · intro h
      obtain ⟨rfl,rfl⟩ := g.2 h
      exact (chosen_ok v hm ho n false).mp m
  · intro h
    by_cases pos : PathCheck.bits (v 6) n
    · exact ⟨1,0,(orientation_ok v ho n 1 0).mpr (by simp [rightBits,pos]),
        (chosen_ok v hm ho n true).mpr (h.1 pos)⟩
    · exact ⟨0,1,(orientation_ok v ho n 0 1).mpr (by simp [rightBits,pos]),
        (chosen_ok v hm ho n false).mpr (h.2 pos)⟩

theorem check_ok (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) :
    check.eval v ↔ (witness v).graphs.Valid (lookup v) (PathCheck.bits (v 6)) :=
  and_congr (main_ok v hm) (sides_ok v hm ho)

theorem check_key (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (correct : lookup v = PathCheck.lookup (Reading.Check.keyOf (v 7))) :
    check.eval v ↔ (witness v).graphs.Valid (PathCheck.lookup (Reading.Check.keyOf (v 7)))
      (PathCheck.bits (v 6)) := by
  rw [check_ok v hm ho,correct]

/-- Every lookup record can be stored using these four H variables.
Entries other than 0 and 1 in the bit position are ignored. -/
theorem fields_onto (K : PathCheck.Lookup) :
    ∃ a b c d : H, fields a b c d = K := by
  obtain ⟨a,ha⟩ := Repr.levels.represent K.domain
  obtain ⟨b,hb⟩ := (Iᵣ ⊗ᵣ Iᵣ).represent (fun t => K.order t.1 t.2)
  obtain ⟨c,hc⟩ := (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ).represent
    (fun t => K.stored t.1 t.2.1 (decide (t.2.2.1 = 1)) t.2.2.2)
  obtain ⟨d,hd⟩ := (Iᵣ ⊗ᵣ Nᵣ ⊗ᵣ Nᵣ ⊗ᵣ Iᵣ ⊗ᵣ Iᵣ).represent
    (fun t => K.edge t.1 t.2.1 (decide (t.2.2.1 = 1)) t.2.2.2.1 t.2.2.2.2)
  have store (s n) (j : Bool) (x) :
      Has c (val s) [num n,num j.toNat,val x] ↔ K.stored s n j x := by
    have eq := hc (s,n,j.toNat,x)
    rw [mem_repr] at eq
    cases j <;> exact eq
  have edge (s n) (j : Bool) (x y) :
      Has d (val s) [num n,num j.toNat,val x,val y] ↔ K.edge s n j x y := by
    have eq := hd (s,n,j.toNat,x,y)
    rw [mem_repr] at eq
    cases j <;> exact eq
  refine ⟨a,b,c,d,?_⟩
  cases K
  simp only [fields,PathCheck.Lookup.mk.injEq]
  exact ⟨funext fun s => propext ((has_level _ _).trans (ha s)),
    funext fun s => funext fun t => propext ((has_levels _ _ _).trans (hb (s,t))),
    funext fun s => funext fun n => funext fun j => funext fun x => propext (store s n j x),
    funext fun s => funext fun n => funext fun j => funext fun x => funext fun y =>
      propext (edge s n j x y)⟩

/-- The compilation holds with any allocation of the free variables. -/
theorem compiled_ok {α : Type} (slots : ℕ → α) (v : α → H)
    (hm : v (slots 0) = mu) (ho : v (slots 1) = zeroHeight 1) :
    (check.compile slots).eval mem v ↔
      (witness (v ∘ slots)).graphs.Valid (lookup (v ∘ slots)) (PathCheck.bits (v (slots 6))) :=
  (check.compile_ok slots v).trans (check_ok (v ∘ slots) hm ho)

def withWitness (v : Env) (w : PathCheck.Witness) : Env
  | 21 => w.height
  | 22 => w.path
  | 23 => w.pos
  | 24 => w.neg
  | 25 => w.branch
  | 26 => w.color
  | k => v k

theorem writes_iff_test (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (correct : lookup v = PathCheck.lookup (Reading.Check.keyOf (v 7))) :
    (∃ p, Tuple.tables.writes (Reading.Check.keyOf (v 7)) p (Reading.Check.wordOf (v 6))) ↔
      ∃ w : PathCheck.Witness, check.eval (withWitness v w) := by
  rw [PathCheck.writes_iff_lookup (v 7) (v 6) (lookup v) correct]
  exact exists_congr fun w => (check_ok (withWitness v w) hm ho).symm

end
end Moore.Bounded.Path
