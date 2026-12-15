import VerifiedTalmud.Catalog
/-! 95a:12–14. Compare roasting the offering itself with eliminating leaven from the household. Pair removal of meat with roasting and the leaven prohibitions with elimination. Use only the two comparisons in this passage. -/
namespace Talmud.IntrinsicRequirementsOfTheSecondPassover
open Catalog

def paragraph12 : List String := ["בכלליה", "דמצות", "ומרורים", "מאי", "קא", "מרבי", "צלי", "אש", "בפרטיה", "מאי", "ממעיט", "ליה", "השבתת", "שאור", "איפוך", "אנא", "מצוה", "דגופיה", "עדיף"]
def paragraph13 : List String := ["בכלליה", "דלא", "ישאירו", "ממנו", "עד", "בקר", "מאי", "קא", "מרבה", "ליה", "לא", "תוציא", "ממנו", "(דדמי", "ליה", "דהאי", "מיפסל", "בנותר", "והאי", "מיפסל", "ביוצא)"]
def paragraph14 : List String := ["בפרטיה", "מאי", "קא", "ממעט", "ליה", "לא", "יראה", "ולא", "ימצא", "(דדמי", "ליה", "דהאי", "אינו", "לוקה", "דהוה", "לאו", "שניתק", "לעשה", "והאי", "אינו", "לוקה", "דהוה", "ליה", "לאו", "שניתק", "לעשה)", "איפוך", "אנא", "מצוה", "דגופיה", "עדיף"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev included (roast removal : Bool) := roast || removal
abbrev applies (direct positive : Bool) := included (direct && positive) (direct && !positive)

theorem textualCase  :
    ((words.drop 5).take 9 = ["מרבי", "צלי", "אש", "בפרטיה", "מאי", "ממעיט", "ליה", "השבתת", "שאור"] ∧
     (words.drop 16).take 3 = ["מצוה", "דגופיה", "עדיף"]) ∧
    (applies true true = true ∧ applies false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 29).take 3 = ["לא", "תוציא", "ממנו"] ∧
     (words.drop 45).take 4 = ["לא", "יראה", "ולא", "ימצא"] ∧
     (words.drop 68).take 3 = ["מצוה", "דגופיה", "עדיף"]) ∧
    (applies d false = applies d true ∧ applies d false = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.IntrinsicRequirementsOfTheSecondPassover
