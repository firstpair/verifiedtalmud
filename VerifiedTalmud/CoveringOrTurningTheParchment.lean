import VerifiedTalmud.Catalog
/-! 98a:13–14. Test the justification for turning the sheet over when the respectful alternative remains possible. Hold the prospect of greater disrespect fixed across the two situations and vary access to covering. -/
namespace Talmud.CoveringOrTurningTheParchment
open Catalog

def paragraph13 : List String := ["היה", "קורא", "בראש", "הגג", "וכו':", "ומי", "שרי", "והתניא", "כותבי", "ספרים", "תפילין", "ומזוזות", "לא", "התירו", "להן", "להפך", "יריעה", "על", "פניה", "אלא", "פורס", "עליה", "את", "הבגד"]
def paragraph14 : List String := ["התם", "אפשר", "הכא", "לא", "אפשר", "ואי", "לא", "אפיך", "איכא", "בזיון", "כתבי", "הקודש", "טפי:"]

def words : List String := paragraph13 ++ paragraph14
abbrev turnOver (coverPossible worseDisgrace : Bool) := !coverPossible && worseDisgrace

theorem textualCase (w : Bool) :
    ((words.drop 12).take 12 = ["לא", "התירו", "להן", "להפך", "יריעה", "על", "פניה", "אלא", "פורס", "עליה", "את", "הבגד"]) ∧
    (turnOver true w = false ∧ turnOver false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    ((words.drop 24).take 13 = ["התם", "אפשר", "הכא", "לא", "אפשר", "ואי", "לא", "אפיך", "איכא", "בזיון", "כתבי", "הקודש", "טפי:"]) ∧
    (turnOver false w ≠ turnOver true w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.CoveringOrTurningTheParchment
