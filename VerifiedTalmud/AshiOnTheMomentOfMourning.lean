import VerifiedTalmud.Catalog
/-! 47b:5. At the sealing of the grave. In the case discussed, atonement requires some experience of the grave and has not yet occurred at sealing. No. The model tests whether an obligation absent at the initial time can be recovered by later atonement. -/
namespace Talmud.AshiOnTheMomentOfMourning
open Catalog

def words : List String := ["רב", "אשי", "אמר", "אבילות", "מאימתי", "קא", "מתחלת", "מסתימת", "הגולל", "כפרה", "מאימתי", "קא", "הויא", "מכי", "חזו", "צערא", "דקברא", "פורתא", "הלכך", "הואיל", "ואידחו", "ידחו"]

abbrev dueAtClosure (closed atoned : Bool) := closed && atoned
abbrev retained (dueInitially laterAtonement : Bool) := dueInitially && laterAtonement

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 6 = ["אבילות", "מאימתי", "קא", "מתחלת", "מסתימת", "הגולל"]) ∧
    (dueAtClosure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (later : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 4 = ["הלכך", "הואיל", "ואידחו", "ידחו"]) ∧
    (retained (dueAtClosure true false) later = false) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

end Talmud.AshiOnTheMomentOfMourning
