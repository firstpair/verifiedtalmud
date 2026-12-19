import VerifiedTalmud.Catalog
/-! 30b:1. No. Falls. -/
namespace Talmud.FourDeathsNotAbolished
open Catalog

def words : List String := ["דין", "ארבע", "מיתות", "לא", "בטלו", "מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג", "או", "חיה", "דורסתו", "ומי", "שנתחייב", "שריפה", "או", "נופל", "בדליקה", "או", "נחש", "מכישו", "ומי", "שנתחייב", "הריגה", "או", "נמסר", "למלכות", "או", "ליסטים", "באין", "עליו", "ומי", "שנתחייב", "חנק", "או", "טובע", "בנהר", "או", "מת", "בסרונכי", "אלא", "איפוך", "אריא", "וגנבי", "בידי", "שמים", "צינים", "ופחים", "בידי", "אדם"]

abbrev deaths5359 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 5 = ["דין", "ארבע", "מיתות", "לא", "בטלו"]) ∧
    (deaths5359 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["מי", "שנתחייב", "סקילה", "או", "נופל", "מן", "הגג"]) ∧
    (deaths5359 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourDeathsNotAbolished
