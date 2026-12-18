import VerifiedTalmud.Catalog
/-! 2a:3. Repairing cisterns first. Marking graves and checking diverse kinds. -/
namespace Talmud.PublicNeedsOnTheIntermediateDays
open Catalog

def words : List String := ["ומתקנין", "את", "קלקולי", "המים", "שברשות", "הרבים", "וחוטטין", "אותן", "ומתקנין", "את", "הדרכים", "ואת", "הרחובות", "ואת", "מקוות", "המים", "ועושין", "כל", "צורכי", "הרבים", "ומציינין", "את", "הקברות", "ויוצאין", "אף", "על", "הכלאים:"]

abbrev works3011 : List String := ["water cisterns","roads","streets","ritual baths","marking graves","diverse kinds"]

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומתקנין", "את", "קלקולי", "המים", "שברשות", "הרבים"]) ∧
    (works3011.head? = some "water cisterns") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 7 = ["ומציינין", "את", "הקברות", "ויוצאין", "אף", "על", "הכלאים:"]) ∧
    (works3011.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PublicNeedsOnTheIntermediateDays
