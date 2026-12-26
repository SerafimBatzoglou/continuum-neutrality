import Moore.Arithmetic
import Moore.LadderCode

/-!
# Bounded presentation and oscillation tests

The fixed environment uses 0 for μ, 1 for ω, 2 through 4 for c,a,b,
5 for the table, 7 for the key and 8 through 16 for the witness. Slots
17 and 18 carry arithmetic. The two free arguments occupy 50 and 51.
-/
namespace Moore.Bounded

open Moore.Syntax Moore.Reading.Check Continuum.FiniteHeight
open Test

def pres : Test :=
  .and (allN 61 (allI 64 (.imp (.has 15 50 [61,64]) (.lt 64 51))))
    (.and (allI 64 (.imp (.lt 64 51) (exN 61 (.has 15 50 [61,64]))))
    (.and (allN 60 (allN 61 (allI 64
      (.imp (.has 15 50 [61,64]) (.imp (.has 15 50 [60,64]) (.eq 60 61))))))
    (.and (allN 60 (allN 61 (allI 63 (allI 64
      (.imp (.has 15 50 [60,63]) (.imp (.has 15 50 [61,64])
        (.iff (.lt 63 64) (exN 62 (.and Moore.Arithmetic.Even (.has 14 50 [62]))))))))))
      (allN 61 (allI 64 (.imp (.has 15 50 [61,64])
        (.iff (.has 7 64 []) (exN 62 (.and Moore.Arithmetic.Odd (.has 14 50 [62]))))))))))

theorem pres_ok {c : O} (h : c < Ordinal.omega 2) (v : Env)
    (hm : v 0 = mu) (ho : v 1 = zeroHeight 1) (ok : Moore.Arithmetic.Valid v)
    {δ d : Reading.I} (hδ : v 50 = val δ) (hd : v 51 = val d) :
    pres.eval v ↔ ((witness v).graphs h).Pres (keyOf (v 7)) δ d := by
  rw [← Reading.Check.Arithmetic.present_iff ok]
  simp [pres,allN,allI,exN,Test.eval,Moore.Arithmetic.Even,Moore.Arithmetic.Odd,
    Moore.Arithmetic.pairing,Moore.Arithmetic.add,Moore.Arithmetic.mul,Moore.Arithmetic.next,
    hδ,hd,hm,ho,an,al,en,num_lt,val_lt,num_eq,Moore.Arithmetic.has_iff,
    Reading.Check.Arithmetic.Present,Reading.Check.Arithmetic.Even,
    Reading.Check.Arithmetic.Odd,Reading.Check.Arithmetic.Next,Reading.Check.Arithmetic.Pairing,
    Witness.graphs,witness,keyOf,mem_repr]
  rfl

namespace Osc

/-- The height certificate includes the totalized zero case. -/
def height (d r m : ℕ) : Test :=
  .or (.and (.neg (look d m r)) (allN 82 (.imp (.lt 82 m) (look d 82 r))))
    (.and (zero m) (allN 82 (look d 82 r)))

def hits (cut d m : ℕ) : Test :=
  .and (leq 57 m) (exX 80 (.and (.and (.has 8 51 [80]) (.lt 80 cut))
    (exI 81 (.and (.has 9 50 [80,81]) (height d 81 m)))))

def x := hits 3 54
def y := hits 4 55
def z := hits 2 56

def start (s : ℕ) : Test :=
  .or (zero s) (exN 72 (.and (x 72) (succ 72 s)))

def hit (w : ℕ → Test) (s m : ℕ) : Test :=
  .and (leq s m) (.and (w m)
    (allN 75 (.imp (leq s 75) (.imp (leq 75 m) (.neg (x 75))))))

def first (w : ℕ → Test) (s m : ℕ) : Test :=
  .and (hit w s m) (allN 71 (.imp (.lt 71 m) (.neg (hit w s 71))))

def occupied (s : ℕ) : Test :=
  .and (start s) (.and (exN 73 (hit y s 73)) (exN 74 (hit z s 74)))

def scan (i v : ℕ) : Test := .has 16 50 [51,58,i,v]

def numbered : Test :=
  .and (allN 68 (.imp (.lt 68 58) (allN 70
    (.imp (scan 68 70) (.and (.lt 70 60) (occupied 70))))))
    (.and (allN 68 (.imp (.lt 68 58) (allN 69 (.imp (.lt 69 58) (allN 70
      (.imp (scan 69 70) (.imp (scan 68 70) (.eq 68 69))))))))
      (allN 70 (.imp (.lt 70 60) (.imp (occupied 70)
        (exN 68 (.and (.lt 68 58) (scan 68 70)))))))

def output : Test :=
  exN 60 (exN 61 (exN 62 (.and (start 60)
    (.and (first y 60 61) (.and (first z 60 62) (.and numbered
      (.iff (.lt 62 61) (.has 14 50 [58]))))))))

theorem height_simp (z : H) (d r : Reading.I) (n : ℕ) :
    ((¬tableOf z d n r ∧ ∀ j < n, tableOf z d j r) ∨
      (n = 0 ∧ ∀ j, tableOf z d j r)) ↔ Height (tableOf z) d r n := Iff.rfl

theorem start_iff (s : ℕ) (P : ℕ → Prop) :
    (s = 0 ∨ ∃ i, P i ∧ s = i + 1) ↔ (s = 0 ∨ P (s - 1)) := by
  constructor
  · rintro (h | ⟨i,hi,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hi)
  · rintro (h | h)
    · exact Or.inl h
    by_cases hs : s = 0
    · exact Or.inl hs
    · exact Or.inr ⟨s-1,h,by omega⟩

def high (omega t d r m : H) : Prop :=
  (¬Has t d [m,r] ∧ All omega fun j => mem j m → Has t d [j,r]) ∨
  ((All omega fun j => ¬mem j m) ∧ All omega fun j => Has t d [j,r])

def hitsRaw (mu omega c t nodes ranks δ j n cut d m : H) : Prop :=
  ¬mem m n ∧ Ex c (fun x => (Has nodes j [x] ∧ mem x cut) ∧
    Ex mu (fun i => Has ranks δ [x,i] ∧ high omega t d i m))

theorem hits_raw (v : Env) (cut d m : ℕ) (hc : cut < 80) (hd : d < 80) (hm : m < 80) :
    (hits cut d m).eval v ↔ hitsRaw (v 0) (v 1) (v 2) (v 5) (v 8) (v 9)
      (v 50) (v 51) (v 57) (v cut) (v d) (v m) := by
  have h (x : ℕ) (h : x < 80) : x ≠ 80 ∧ x ≠ 81 ∧ x ≠ 82 := by omega
  obtain ⟨c0,c1,c2⟩ := h cut hc
  obtain ⟨d0,d1,d2⟩ := h d hd
  obtain ⟨m0,m1,m2⟩ := h m hm
  have m3 : m ≠ 119 := by omega
  simp [hits,exX,exI,allN,height,look,leq,zero,Test.eval,hitsRaw,high,c0,
    d0,d1,d2,m0,m1,m2,m3]

theorem least (m : ℕ) : (∀ n, m ≤ n) ↔ m = 0 :=
  ⟨fun h => Nat.eq_zero_of_le_zero (h 0),fun e n => by omega⟩

theorem hits_interp {c k : O} (hc : c < Ordinal.omega 2) (hk : k < Ordinal.omega 2)
    (v : Env) (δ j d : Reading.I) (n m : ℕ) :
    hitsRaw mu (zeroHeight 1) (atOrd hc) (v 5) (v 8) (v 9)
      (val δ) (val j) (num n) (atOrd hk) (val d) (num m) ↔
      m ∈ ((witness v).graphs hc).Heights (tableOf (v 5)) δ j k d n := by
  simp [hitsRaw,high,exx,el,an,pt_ord,num_lt,least,look_ok,Graphs.Heights,Height,
    Reading.proj,Witness.graphs,witness,mem_repr]
  intro _
  rfl

end Osc

def compareTest : Test :=
  exI 52 (exI 53 (exI 54 (exI 55 (exI 56
    (.and (.has 10 50 [52]) (.and (.has 10 51 [53]) (.and (.has 11 50 [54])
      (.and (.has 12 50 [55]) (.and (.has 13 50 [56])
      (exN 57 (.and (Osc.height 52 53 57)
        (allN 58 (.imp (.lt 58 57) Osc.output)))))))))))))

set_option maxHeartbeats 750000 in
theorem output_ok {a b c : O} (ha : a < Ordinal.omega 2) (hb : b < Ordinal.omega 2)
    (hc : c < Ordinal.omega 2) (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (hv : v 2 = atOrd hc) (hva : v 3 = atOrd ha) (hvb : v 4 = atOrd hb)
    {δ j u d w : Reading.I} {n k : ℕ} (hδ : v 50 = val δ) (hj : v 51 = val j)
    (hu : v 54 = val u) (hd : v 55 = val d) (hw : v 56 = val w)
    (hn : v 57 = num n) (hk : v 58 = num k) :
    Osc.output.eval v ↔
    let R := (witness v).graphs hc
    R.Output δ j k (R.Heights (tableOf (v 5)) δ j a u n)
      (R.Heights (tableOf (v 5)) δ j b d n) (R.Heights (tableOf (v 5)) δ j c w n) := by
  have nx (i j : ℕ) : (i < j ∧ ∀ m, i < m → j ≤ m) ↔ j = i + 1 := by
    simpa using succ_iff i j
  simp (config := {maxSteps := 110000}) [Osc.output,Osc.numbered,Osc.scan,Osc.first,
    Osc.occupied,Osc.hit,Osc.start,Osc.x,Osc.y,Osc.z,Osc.hits_raw,succ,zero,leq,allN,exN,
    Test.eval,hm,ho,hv,hva,hvb,hδ,hj,hu,hd,hw,hn,hk,an,en,num_eq,num_lt,
    Osc.hits_interp,Graphs.Output,First,Reading.Scan.Occupied,Reading.Scan.Hit,
    Osc.least,nx,Osc.start_iff]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

theorem compare_ok {a b c : O} (ha : a < Ordinal.omega 2) (hb : b < Ordinal.omega 2)
    (hc : c < Ordinal.omega 2) (v : Env) (hm : v 0 = mu) (ho : v 1 = zeroHeight 1)
    (hv : v 2 = atOrd hc) (hva : v 3 = atOrd ha) (hvb : v 4 = atOrd hb)
    {δ j : Reading.I} (hδ : v 50 = val δ) (hj : v 51 = val j) :
    compareTest.eval v ↔ ((witness v).graphs hc).Compare (tableOf (v 5)) a b δ j := by
  have out (d i u r w : Reading.I) (n k : ℕ) :
      Osc.output.eval (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update v 52 (val d)) 53 (val i))
          54 (val u)) 55 (val r)) 56 (val w)) 57 (num n)) 58 (num k)) ↔
      let R := (witness v).graphs hc
      R.Output δ j k (R.Heights (tableOf (v 5)) δ j a u n)
        (R.Heights (tableOf (v 5)) δ j b r n) (R.Heights (tableOf (v 5)) δ j c w n) := by
    let V := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update v 52 (val d)) 53 (val i))
        54 (val u)) 55 (val r)) 56 (val w)) 57 (num n)) 58 (num k)
    simpa [V,witness] using output_ok ha hb hc V (by simp [V,hm]) (by simp [V,ho])
      (by simp [V,hv]) (by simp [V,hva]) (by simp [V,hvb]) (δ := δ) (j := j)
      (u := u) (d := r) (w := w) (n := n) (k := k) (by simp [V,hδ])
      (by simp [V,hj]) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V]) (by simp [V])
  simp [compareTest,Osc.height,look,zero,allN,exN,exI,Test.eval,hm,ho,hδ,hj,
    an,en,el,num_lt,look_ok,Graphs.Compare,Height,Osc.least,out]
  simp only [Witness.graphs,witness,mem_repr]
  rfl

end Moore.Bounded
