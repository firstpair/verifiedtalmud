import VerifiedTalmud.Catalog
/-! 25b:1. Track fruit and renewed growth as separate features in the analogy. Adding the cedar supplies renewal regardless of whether the palm has already supplied fruit. The reward symbolized by fruit requires the palm. Within the teaching both images are necessary for both affirmations. -/
namespace Talmud.ThePalmAndCedarTogether
open Catalog

def words : List String := ["אין", "גזעו", "מחליף", "אף", "צדיק", "ח\"ו", "אין", "גזעו", "מחליף", "לכך", "נאמר", "ארז", "אילו", "נאמר", "ארז", "ולא", "נאמר", "תמר", "הייתי", "אומר", "מה", "ארז", "אין", "עושה", "פירות", "אף", "צדיק", "ח\"ו", "אין", "עושה", "פירות", "לכך", "נאמר", "תמר", "ונאמר", "ארז"]

abbrev images300 (palm cedar : Bool) := (palm, cedar)

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["אין", "גזעו", "מחליף"] ∧
     (words.drop 9).take 3 = ["לכך", "נאמר", "ארז"]) ∧
    ((images300 p false).2 = false ∧ (images300 p true).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p c : Bool) :
    ((words.drop 20).take 5 = ["מה", "ארז", "אין", "עושה", "פירות"] ∧
     (words.drop 31).take 5 = ["לכך", "נאמר", "תמר", "ונאמר", "ארז"]) ∧
    (images300 p c = (true,true) ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.ThePalmAndCedarTogether
