import VerifiedTalmud.Catalog
/-! 47a:12. When the highest sanctity premise fails this clause alone excludes no location. Only slaughter of the most sacred order outside the north breaches this particular condition. -/
namespace Talmud.NorthernLimitOfTheOpeningRule
open Catalog

def words : List String := ["מתני׳", "איזהו", "מקומן", "של", "זבחים", "קדשי", "קדשים", "שחיטתן", "בצפון"]

abbrev location351 (highest north : Bool) := !highest || north

theorem textualCase (n : Bool) :
    ((words.drop 5).take 2 = ["קדשי", "קדשים"]) ∧
    (location351 false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (h n : Bool) :
    ((words.drop 7).take 2 = ["שחיטתן", "בצפון"]) ∧
    (location351 h n = false ↔ h = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases n <;> decide

end Talmud.NorthernLimitOfTheOpeningRule
