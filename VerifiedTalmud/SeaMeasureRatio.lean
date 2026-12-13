import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 1:5:4. The two capacity reports are reconciled as two thousand liquid and three thousand dry measures.
MODEL: Test uniform proportional conversion, using thirty seah per kor. Do not assume the earlier unmatched geometric numbers follow from exact geometry.
-/
namespace Talmud.SeaMeasureRatio
open Catalog

def test (l d : Nat) := 2000*d=3000*l

theorem criterion (l d : Nat) (q : test l d) :
    l%2=0 ∧ d%3=0 ∧ d-l=l/2 := by
  simp [test] at * <;> omega

theorem boundary (d : Nat) :
    test 40 d ↔ d=2*30 := by
  simp [test] at * <;> grind

end Talmud.SeaMeasureRatio
