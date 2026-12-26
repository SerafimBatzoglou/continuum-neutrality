import Moore.PsiStatic

/-!
# Graph conditions on Boolean names for Ψ

All quantifiers here range over ground ordinals. The inputs and supplied
witnesses are finite-arity Boolean relations, without membership names.
The displayed implications use the complete Boolean algebra operations.
-/
namespace Moore.PsiBool
noncomputable section
open Ordinal
open Continuum (Value)
open Continuum.Value (all_at some_at imp_at inf_at)
open scoped Classical

variable {P : Type} [Preorder P]

def values (a b c : O) : Vals
  | 0 => ω₁
  | 1 => ω
  | 2 => c
  | 3 => a
  | 4 => b
  | _ => 0

def allO (a : O) (f : O → Value P) := ⨅ i : a.ToType, f (grd _ i)
def exO (a : O) (f : O → Value P) := ⨆ i : a.ToType, f (grd _ i)
def less (i j : O) := Value.const P (i < j)
def same (i j : O) := Value.const P (i = j)
def implies (x y : Value P) := xᶜ ⊔ y

local infixr:54 " ⟹ᵇ " => implies
local infix:55 " ⟺ᵇ " => agree

def natZero (i : O) : Value P := allO ω fun j => (less j i)ᶜ

def natNext (i j : O) : Value P :=
  less i j ⊓ allO ω fun k => less i k ⟹ᵇ (less k j)ᶜ

def lim (d : O) : Value P :=
  exO ω₁ (fun x => less x d) ⊓
  allO ω₁ fun x => less x d ⟹ᵇ exO ω₁ fun y => less x y ⊓ less y d

def ladder (T : Grid P) (d : O) : Value P :=
  allO ω (fun n => T [d,n,d]) ⊓
  (allO ω (fun n => allO ω fun k => less n k ⟹ᵇ
    exO ω₁ fun x => T [d,n,x] ⊓ (T [d,k,x])ᶜ) ⊓
   allO ω₁ fun x => less x d ⟹ᵇ exO ω fun n => (T [d,n,x])ᶜ)

def admissible (T : Grid P) : Value P :=
  allO ω₁ (fun d => allO ω fun n =>
    allO ω₁ (fun x => (T [d,n,x])ᶜ) ⊔
    exO ω₁ fun y => allO ω₁ fun x => T [d,n,x] ⟺ᵇ less y x) ⊓
  allO ω₁ fun d => lim d ⟹ᵇ ladder T d

theorem guard_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.guard = admissible (g 5) := rfl

def single (d : O) (f : O → Value P) : Value P :=
  exO d fun y => f y ⊓ allO d fun z => f z ⟹ᵇ same z y

def functions (c : O) (g : Data P) : Value P :=
  allO ω₁ (fun i => allO c fun x => single ω₁ fun r => g 9 [i,x,r]) ⊓
  (allO ω₁ (fun i => single ω₁ fun r => g 10 [i,r]) ⊓
  (allO ω₁ (fun i => single ω₁ fun r => g 11 [i,r]) ⊓
  (allO ω₁ (fun i => single ω₁ fun r => g 12 [i,r]) ⊓
  (allO ω₁ (fun i => single ω₁ fun r => g 13 [i,r]) ⊓
  (allO ω₁ (fun i => allO ω fun n => single ω₁ fun r => g 15 [i,n,r]) ⊓
   allO ω₁ fun i => allO ω₁ fun j => allO ω fun n => allO ω fun k =>
     single ω fun r => g 16 [i,j,n,k,r])))))

/-- The rank map identifies the segment below k of row i with d. -/
def segment (g : Data P) (c i k d : O) : Value P :=
  let below := fun x => g 8 [i,x] ⊓ less x k
  allO c (fun x => below x ⟹ᵇ allO ω₁ fun r => g 9 [i,x,r] ⟹ᵇ less r d) ⊓
  (allO c (fun x => below x ⟹ᵇ allO c fun y => below y ⟹ᵇ allO ω₁ fun r =>
     allO ω₁ fun t => g 9 [i,x,r] ⟹ᵇ g 9 [i,y,t] ⟹ᵇ (less x y ⟺ᵇ less r t)) ⊓
   allO ω₁ fun r => less r d ⟹ᵇ exO c fun x => below x ⊓ g 9 [i,x,r])

def rows (g : Data P) (a b c : O) : Value P :=
  allO ω₁ fun i => exO ω₁ fun d => exO ω₁ fun u => exO ω₁ fun v => exO ω₁ fun w =>
    g 10 [i,d] ⊓ (g 11 [i,u] ⊓ (g 12 [i,v] ⊓ (g 13 [i,w] ⊓
    (segment g c i ω₁ d ⊓ (segment g c i a u ⊓ (segment g c i b v ⊓ (segment g c i c w ⊓
      allO c fun x => less x ω₁ ⟹ᵇ (g 8 [i,x] ⟺ᵇ less x d))))))))

def filtration (g : Data P) (a b c : O) : Value P :=
  let increase := allO ω₁ fun i => allO ω₁ fun j => less i j ⟹ᵇ
    allO ω₁ fun x => allO ω₁ fun y => g 10 [i,x] ⟹ᵇ g 10 [j,y] ⟹ᵇ less x y
  let mono := allO ω₁ fun i => allO ω₁ fun j => (less j i)ᶜ ⟹ᵇ
    allO c fun x => g 8 [i,x] ⟹ᵇ g 8 [j,x]
  let cover := allO c fun x => exO ω₁ fun i => g 8 [i,x]
  let cont := allO ω₁ fun d => lim d ⟹ᵇ allO c fun x =>
    g 8 [d,x] ⟹ᵇ exO ω₁ fun j => less j d ⊓ g 8 [j,x]
  functions c g ⊓ (rows g a b c ⊓ (increase ⊓ (mono ⊓ (cover ⊓ cont))))

set_option maxHeartbeats 1800000 in
theorem filtration_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.Rows.earlier = filtration g a b c := rfl

def pairing (g : Data P) (i j k : O) : Value P :=
  (less i j ⊓ exO ω fun n => g 18 [j,j,n] ⊓ g 17 [n,i,k]) ⊔
  ((less i j)ᶜ ⊓ exO ω fun n => exO ω fun m =>
    g 18 [i,i,n] ⊓ (g 17 [n,i,m] ⊓ g 17 [m,j,k]))

def even (g : Data P) (i j k : O) : Value P :=
  exO ω fun n => pairing g i j n ⊓ g 17 [n,n,k]

def odd (g : Data P) (j k : O) : Value P :=
  exO ω fun n => g 17 [j,j,n] ⊓ natNext n k

/-- Enumeration of d. Bits in row δ code its order and the initial key. -/
def present (g : Data P) (δ d : O) : Value P :=
  let bounded := allO ω fun j => allO ω₁ fun y => g 15 [δ,j,y] ⟹ᵇ less y d
  let onto := allO ω₁ fun y => less y d ⟹ᵇ exO ω fun j => g 15 [δ,j,y]
  let inj := allO ω fun i => allO ω fun j => allO ω₁ fun y =>
    g 15 [δ,j,y] ⟹ᵇ g 15 [δ,i,y] ⟹ᵇ same i j
  let ord := allO ω fun i => allO ω fun j => allO ω₁ fun x => allO ω₁ fun y =>
    g 15 [δ,i,x] ⟹ᵇ g 15 [δ,j,y] ⟹ᵇ (less x y ⟺ᵇ exO ω fun k => even g i j k ⊓ g 14 [δ,k])
  let read := allO ω fun j => allO ω₁ fun y => g 15 [δ,j,y] ⟹ᵇ
    (g 7 [y] ⟺ᵇ exO ω fun k => odd g j k ⊓ g 14 [δ,k])
  bounded ⊓ (onto ⊓ (inj ⊓ (ord ⊓ read)))

def height (T : Grid P) (d r m : O) : Value P :=
  ((T [d,m,r])ᶜ ⊓ allO ω fun n => less n m ⟹ᵇ T [d,n,r]) ⊔
  (natZero m ⊓ allO ω fun n => T [d,n,r])

def hitHeight (g : Data P) (c δ j n cut d m : O) : Value P :=
  (less m n)ᶜ ⊓ exO c fun x => (g 8 [j,x] ⊓ less x cut) ⊓
    exO ω₁ fun r => g 9 [δ,x,r] ⊓ height (g 5) d r m

def start (X : O → Value P) (s : O) : Value P :=
  natZero s ⊔ exO ω fun i => X i ⊓ natNext i s

def hit (X Y : O → Value P) (s m : O) : Value P :=
  (less m s)ᶜ ⊓ (Y m ⊓ allO ω fun t => (less t s)ᶜ ⟹ᵇ (less m t)ᶜ ⟹ᵇ (X t)ᶜ)

def firstHit (X Y : O → Value P) (s m : O) : Value P :=
  hit X Y s m ⊓ allO ω fun i => less i m ⟹ᵇ (hit X Y s i)ᶜ

def occupied (X Y Z : O → Value P) (s : O) : Value P :=
  start X s ⊓ (exO ω (hit X Y s) ⊓ exO ω (hit X Z s))

/-- Exactly k occupied starts below s, via the scan relation. -/
def numbered (g : Data P) (X Y Z : O → Value P) (δ j k s : O) : Value P :=
  let scan := fun i v => g 16 [δ,j,k,i,v]
  let occ := occupied X Y Z
  allO ω (fun i => less i k ⟹ᵇ allO ω fun v => scan i v ⟹ᵇ less v s ⊓ occ v) ⊓
  (allO ω (fun i => less i k ⟹ᵇ allO ω fun l => less l k ⟹ᵇ allO ω fun v =>
    scan l v ⟹ᵇ scan i v ⟹ᵇ same i l) ⊓
   allO ω fun v => less v s ⟹ᵇ occ v ⟹ᵇ exO ω fun i => less i k ⊓ scan i v)

def output (g : Data P) (X Y Z : O → Value P) (δ j k : O) : Value P :=
  exO ω fun s => exO ω fun y => exO ω fun z =>
    start X s ⊓ (firstHit X Y s y ⊓ (firstHit X Z s z ⊓
      (numbered g X Y Z δ j k s ⊓ (less z y ⟺ᵇ g 14 [δ,k]))))

def comparison (g : Data P) (a b c δ j : O) : Value P :=
  exO ω₁ fun d => exO ω₁ fun t => exO ω₁ fun u => exO ω₁ fun v => exO ω₁ fun w =>
    g 10 [δ,d] ⊓ (g 10 [j,t] ⊓ (g 11 [δ,u] ⊓ (g 12 [δ,v] ⊓ (g 13 [δ,w] ⊓
      exO ω fun n => height (g 5) d t n ⊓ allO ω fun k => less k n ⟹ᵇ
        output g (hitHeight g c δ j n a u) (hitHeight g c δ j n b v) (hitHeight g c δ j n c w) δ j k))))

def limits (g : Data P) (a b c : O) : Value P :=
  allO ω₁ fun δ => lim δ ⟹ᵇ exO ω₁ fun d => g 10 [δ,d] ⊓
    (ladder (g 5) d ⊓ (present g δ d ⊓ exO ω₁ fun t => less t δ ⊓
      allO ω₁ fun j => less j δ ⟹ᵇ less t j ⟹ᵇ comparison g a b c δ j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem limits_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.limits = limits g a b c := rfl

abbrev Binary (P : Type) [Preorder P] := O → O → Value P

def restrict (nodes : O → Value P) (rel : Binary P) (x y : O) :=
  nodes x ⊓ (nodes y ⊓ (same x y ⊔ rel x y))

def tree (r h : Binary P) : Value P :=
  let dom := allO ω₁ fun x => allO ω₁ fun y => r x y ⟹ᵇ r x x ⊓ r y y
  let full := allO ω₁ fun x => r x x ⟹ᵇ exO ω₁ (h x)
  let func := allO ω₁ fun x => allO ω₁ fun i => allO ω₁ fun j =>
    r x x ⟹ᵇ h x i ⟹ᵇ h x j ⟹ᵇ same i j
  let trans := allO ω₁ fun x => allO ω₁ fun y => allO ω₁ fun z =>
    r x y ⟹ᵇ r y z ⟹ᵇ r x z
  let mono := allO ω₁ fun x => allO ω₁ fun y => allO ω₁ fun i => allO ω₁ fun j =>
    r x y ⟹ᵇ h x i ⟹ᵇ h y j ⟹ᵇ (less j i)ᶜ
  let pred := allO ω₁ fun x => allO ω₁ fun i => allO ω₁ fun j =>
    r x x ⟹ᵇ h x j ⟹ᵇ (less j i)ᶜ ⟹ᵇ exO ω₁ fun y => r y x ⊓ h y i
  let uniq := allO ω₁ fun x => allO ω₁ fun y => allO ω₁ fun z => allO ω₁ fun i =>
    r x z ⟹ᵇ r y z ⟹ᵇ h x i ⟹ᵇ h y i ⟹ᵇ same x y
  dom ⊓ (full ⊓ (func ⊓ (trans ⊓ (mono ⊓ (pred ⊓ uniq)))))

def branch (r h : Binary P) (b : O → Value P) : Value P :=
  tree r h ⊓
    (allO ω₁ (fun x => b x ⟹ᵇ allO ω₁ fun y => b y ⟹ᵇ r x y ⊔ r y x) ⊓
     allO ω₁ fun i => exO ω₁ fun x => b x ⊓ h x i)

def specialize (r h f : Binary P) : Value P :=
  tree r h ⊓
    (allO ω₁ (fun x => r x x ⟹ᵇ exO ω (f x)) ⊓
     allO ω₁ fun x => allO ω₁ fun y => allO ω fun k =>
        r x y ⟹ᵇ f x k ⟹ᵇ f y k ⟹ᵇ same x y)

def main (g : Data P) : Value P :=
  branch (restrict (fun x => g 27 [x]) (fun x y => g 28 [x,y]))
    (fun x i => g 21 [x,i]) (fun x => g 22 [x])

def along (g : Data P) (n d : O) : Binary P :=
  restrict (fun x => exO ω₁ fun s => g 22 [s] ⊓ g 29 [s,n,d,x])
    (fun x y => exO ω₁ fun s => g 22 [s] ⊓ g 30 [s,n,d,x,y])

def positive (g : Data P) (n d : O) : Value P :=
  branch (along g n d) (fun x i => g 23 [n,x,i]) (fun x => g 25 [n,x])

def negative (g : Data P) (n d : O) : Value P :=
  specialize (along g n d) (fun x i => g 24 [n,x,i]) (fun x k => g 26 [n,x,k])

def sides (g : Data P) : Value P :=
  allO ω fun n =>
    (g 6 [n] ⟹ᵇ positive g n 1 ⊓ negative g n 0) ⊓
    ((g 6 [n])ᶜ ⟹ᵇ positive g n 0 ⊓ negative g n 1)

theorem main_eq (a b c : O) (g : Data P) :
    eval g (values a b c) Bounded.Path.main = main g := rfl


end
end Moore.PsiBool
