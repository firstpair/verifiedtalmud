import VerifiedTalmud.Catalog
/-! 22a:1. Continue Ulla’s statement on 21b. Hold Scripture and Mishna study fixed and vary service to scholars, through which the reasoning is learned. The contrast requires both accomplishments. The profile describes this example without classifying everyone who lacks apprenticeship. -/
namespace Talmud.UllasMissingApprenticeship
open Catalog

def words : List String := ["שקרא", "ושנה", "ולא", "שימש", "תלמידי", "חכמים"]

abbrev profile281 (readText learned served : Bool) := readText && learned && !served

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["שקרא", "ושנה", "ולא", "שימש", "תלמידי", "חכמים"]) ∧
    (profile281 true true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r m : Bool) :
    ((words.drop 0).take 2 = ["שקרא", "ושנה"] ∧
     (words.drop 2).take 4 = ["ולא", "שימש", "תלמידי", "חכמים"]) ∧
    (profile281 r m false = true ↔ r = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases m <;> decide

end Talmud.UllasMissingApprenticeship
