import VerifiedTalmud.Catalog
/-! 18a:8. For the calendar configuration in the question, 29 Adar is independently protected as the day before the daily-offering commemoration. The Aramaic says day before, where the aligned English says first day. Follow the Aramaic here and in the opening question on 18a. Compare retaining and canceling the ground that follows the twenty-eighth. The result changes only when the independent ground from the following day is absent. -/
namespace Talmud.TheIndependentGroundForAdarTwentyNine
open Catalog

def words : List String := ["השתא", "דאתית", "להכי", "עשרים", "ותשעה", "נמי", "כיון", "דאילו", "מיקלע", "מילתא", "ובטליניה", "לעשרים", "ותמניא", "עשרין", "ותשעה", "גופיה", "אסור", "דה\"ל", "יומא", "דמקמי", "יומא", "דאיתוקם", "תמידא"]

abbrev protected929 (after28 beforeOffering : Bool) := after28 || beforeOffering

theorem textualCase (before : Bool) :
    ((words.drop 10).take 7 = ["ובטליניה", "לעשרים", "ותמניא", "עשרין", "ותשעה", "גופיה", "אסור"]) ∧
    (protected929 false before = true ↔ before = true) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

theorem consequence (before : Bool) :
    ((words.drop 17).take 6 = ["דה\"ל", "יומא", "דמקמי", "יומא", "דאיתוקם", "תמידא"]) ∧
    (protected929 true before ≠ protected929 false before ↔ before = false) := by
  refine ⟨by decide, ?_⟩
  cases before <;> decide

end Talmud.TheIndependentGroundForAdarTwentyNine
