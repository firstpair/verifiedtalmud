import VerifiedTalmud.Catalog
/-! 135a:1. Assume eligibility rules out a pending levirate bond. Model his assertion without deciding whether his testimony is accepted. Check the converse using only this implication, leaving other qualifications open. -/
namespace Talmud.TheDyingMansClaimAboutHisWife
open Catalog

def words : List String := ["ההוא", "דהוה", "קא", "שכיב", "אמרו", "ליה", "אתתיה", "למאן", "אמר", "להו", "חזיא", "לכהנא", "רבה"]

abbrev coherent (eligible bound : Bool) := !eligible || !bound

theorem textualCase (b : Bool) :
    ((words.drop 6).take 2 = ["אתתיה", "למאן"] ∧
     (words.drop 8).take 5 = ["אמר", "להו", "חזיא", "לכהנא", "רבה"]) ∧
    (coherent true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 10).take 3 = ["חזיא", "לכהנא", "רבה"]) ∧
    (coherent false false = true ∧ coherent true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDyingMansClaimAboutHisWife
