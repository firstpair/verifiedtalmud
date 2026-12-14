import VerifiedTalmud.Catalog
/-! 4b:14–15. First flag: the second answer, that the sinner should not profit; second: she was prevented by outside circumstances from examining. A negligent woman is penalized on either answer. When she was prevented from examining, the first answer still penalizes her; the second does not, since she did not sin. -/
namespace Talmud.SinnerShouldNotProfit
open Catalog

def paragraph14 : List String := ["איבעית", "אימא", "שלא", "יהא", "חוטא", "נשכר"]
def paragraph15 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאתניסה", "ולא", "בדקה"]

def words : List String := paragraph14 ++ paragraph15
abbrev retroPenalty (secondAnswer prevented : Bool) : Bool := !(secondAnswer && prevented)

theorem textualCase (a : Bool) :
    ((words.drop 2).take 4 = ["שלא", "יהא", "חוטא", "נשכר"]) ∧
    (retroPenalty a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 10).take 3 = ["דאתניסה", "ולא", "בדקה"]) ∧
    (retroPenalty false true = true ∧ retroPenalty true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinnerShouldNotProfit
