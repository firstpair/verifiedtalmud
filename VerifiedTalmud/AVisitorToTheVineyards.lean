import VerifiedTalmud.Catalog
/-! 31a:7. The direction there refers back to the vineyards. Model the reported conduct as a conditional within this account. The report does not assert that every visitor lacked a wife. The countermodel tests entailment only. -/
namespace Talmud.AVisitorToTheVineyards
open Catalog

def words : List String := ["בנות", "ישראל", "יוצאות", "וחולות", "בכרמים", "תנא", "מי", "שאין", "לו", "אשה", "נפנה", "לשם:"]

abbrev reported67 (hasWife goes : Bool) := hasWife = false → goes = true

theorem textualCase (g : Bool) :
    ((words.drop 0).take 5 = ["בנות", "ישראל", "יוצאות", "וחולות", "בכרמים"] ∧
     (words.drop 6).take 6 = ["מי", "שאין", "לו", "אשה", "נפנה", "לשם:"]) ∧
    (reported67 false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 5).take 7 = ["תנא", "מי", "שאין", "לו", "אשה", "נפנה", "לשם:"]) ∧
    (reported67 true true ∧ reported67 true false ∧ ¬ reported67 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AVisitorToTheVineyards
