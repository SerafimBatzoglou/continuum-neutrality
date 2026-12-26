import Moore.RankGraph

/-!
Checking the full tuple rank with bounded quantifiers. The comparison
of two maxima uses the existence of a coordinate of the second tuple
strictly above every coordinate of the first.
-/
namespace Moore.Bounded.Rank
open Moore.Ranks Moore.Syntax Continuum.FiniteHeight
open Test
set_option maxHeartbeats 2800000

def smaller : Test :=
  (.or
    (.and (.lt 50 60) (.and (.lt 51 60) (.and (.lt 52 60) (.and (.lt 53 60) (.and (.lt 54 60) (.lt 55 60)))))) (.or
    (.and (.lt 50 61) (.and (.lt 51 61) (.and (.lt 52 61) (.and (.lt 53 61) (.and (.lt 54 61) (.lt 55 61)))))) (.or
    (.and (.lt 50 62) (.and (.lt 51 62) (.and (.lt 52 62) (.and (.lt 53 62) (.and (.lt 54 62) (.lt 55 62)))))) (.or
    (.and (.lt 50 63) (.and (.lt 51 63) (.and (.lt 52 63) (.and (.lt 53 63) (.and (.lt 54 63) (.lt 55 63)))))) (.or
    (.and (.lt 50 64) (.and (.lt 51 64) (.and (.lt 52 64) (.and (.lt 53 64) (.and (.lt 54 64) (.lt 55 64)))))) (.and (.lt 50 65) (.and (.lt 51 65) (.and (.lt 52 65) (.and (.lt 53 65) (.and (.lt 54 65) (.lt 55 65)))))))))))

def greater : Test :=
  (.or
    (.and (.lt 60 50) (.and (.lt 61 50) (.and (.lt 62 50) (.and (.lt 63 50) (.and (.lt 64 50) (.lt 65 50)))))) (.or
    (.and (.lt 60 51) (.and (.lt 61 51) (.and (.lt 62 51) (.and (.lt 63 51) (.and (.lt 64 51) (.lt 65 51)))))) (.or
    (.and (.lt 60 52) (.and (.lt 61 52) (.and (.lt 62 52) (.and (.lt 63 52) (.and (.lt 64 52) (.lt 65 52)))))) (.or
    (.and (.lt 60 53) (.and (.lt 61 53) (.and (.lt 62 53) (.and (.lt 63 53) (.and (.lt 64 53) (.lt 65 53)))))) (.or
    (.and (.lt 60 54) (.and (.lt 61 54) (.and (.lt 62 54) (.and (.lt 63 54) (.and (.lt 64 54) (.lt 65 54)))))) (.and (.lt 60 55) (.and (.lt 61 55) (.and (.lt 62 55) (.and (.lt 63 55) (.and (.lt 64 55) (.lt 65 55)))))))))))

def lex : Test :=
  (.or (.lt 50 60) (.and (.eq 50 60) (.or (.lt 51 61) (.and (.eq 51 61) (.or (.lt 52 62) (.and (.eq 52 62) (.or (.lt 53 63) (.and (.eq 53 63) (.or (.lt 54 64) (.and (.eq 54 64) (.lt 55 65)))))))))))

def before : Test :=
  .or smaller (.and (.and (.neg smaller) (.neg greater)) lex)

theorem earlier (v : Env) (a b : Six)
    (h50 : v 50 = atM a.1)
    (h51 : v 51 = atM a.2.1)
    (h52 : v 52 = atM a.2.2.1)
    (h53 : v 53 = atM a.2.2.2.1)
    (h54 : v 54 = atM a.2.2.2.2.1)
    (h55 : v 55 = atM a.2.2.2.2.2)
    (h60 : v 60 = atM b.1)
    (h61 : v 61 = atM b.2.1)
    (h62 : v 62 = atM b.2.2.1)
    (h63 : v 63 = atM b.2.2.2.1)
    (h64 : v 64 = atM b.2.2.2.2.1)
    (h65 : v 65 = atM b.2.2.2.2.2) :
    before.eval v ↔ Tuple.block.earlier a b := by
  have mx : smaller.eval v ↔ Tuple.block.peak a < Tuple.block.peak b := by
    simp only [smaller,Test.eval,h50,h51,h52,h53,h54,h55,h60,h61,h62,h63,h64,h65,atM_lt,
      Tuple.block,Continuum.Packing.Block.pair,Continuum.Packing.coord,id_eq,lt_max_iff]
    simp only [max_lt_iff]
  have my : greater.eval v ↔ Tuple.block.peak b < Tuple.block.peak a := by
    simp only [greater,Test.eval,h50,h51,h52,h53,h54,h55,h60,h61,h62,h63,h64,h65,atM_lt,
      Tuple.block,Continuum.Packing.Block.pair,Continuum.Packing.coord,id_eq,lt_max_iff]
    simp only [max_lt_iff]
  have lx : lex.eval v ↔ Tuple.block.lex a b := by
    simp only [lex,Test.eval,h50,h51,h52,h53,h54,h55,h60,h61,h62,h63,h64,h65,atM_lt,atM_eq,
      Tuple.block,Continuum.Packing.Block.pair,Continuum.Packing.coord,Prod.lex_def]
  have eq (u w : Continuum.Mu) : (¬u < w) ∧ (¬w < u) ↔ u = w :=
    ⟨fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1),
      by rintro rfl; simp⟩
  simp only [before,Test.eval,mx,my,lx,eq,Continuum.Packing.Block.earlier_iff]

def total : Test :=
  (allI 50 (allI 51 (allI 52 (allI 53 (allI 54 (allI 55 (exI 56 (.has 31 50 [51,52,53,54,55,56]))))))))

def compare : Test :=
  (allI 50 (allI 51 (allI 52 (allI 53 (allI 54 (allI 55 (allI 60 (allI 61 (allI 62 (allI 63 (allI 64 (allI 65 (allI 56 (allI 66 
    (.imp (.has 31 50 [51,52,53,54,55,56]) (.imp (.has 31 60 [61,62,63,64,65,66]) (.iff (.lt 56 66) before)))))))))))))))))

def initial : Test :=
  (allI 50 (allI 51 (allI 52 (allI 53 (allI 54 (allI 55 (allI 56 (.imp (.has 31 50 [51,52,53,54,55,56]) (allI 66 (.imp (.lt 66 56) (exI 60 (exI 61 (exI 62 (exI 63 (exI 64 (exI 65 (.has 31 60 [61,62,63,64,65,66])))))))))))))))))

def check : Test := .and total (.and compare initial)

theorem check_ok (v : Env) (hm : v 0 = mu) :
    check.eval v ↔ Valid (v 31) := by
  unfold check Valid
  rw [Test.eval,Test.eval]
  refine and_congr ?_ (and_congr ?_ ?_)
  · simp [total,allI,exI,Test.eval,hm,allM,exM,graph,Prod.forall]
  · simp (config := {maxSteps := 150000}) [compare,allI,Test.eval,hm,allM,graph,Prod.forall,atM_lt]
    iterate 14 (apply forall_congr'; intro)
    iterate 2 (apply imp_congr_right; intro)
    apply iff_congr Iff.rfl
    apply earlier <;> simp
  · simp (config := {maxSteps := 150000}) [initial,allI,exI,Test.eval,hm,allM,exM,graph,Prod.forall,Prod.exists,atM_lt]

end Moore.Bounded.Rank
