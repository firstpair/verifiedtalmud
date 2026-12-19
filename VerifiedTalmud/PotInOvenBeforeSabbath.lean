import VerifiedTalmud.Catalog
/-! 18b:2. No. Forbidden for the time. -/
namespace Talmud.PotInOvenBeforeSabbath
open Catalog

def words : List String := ["מאן", "תנא", "להא", "דת\"ר", "לא", "תמלא", "אשה", "קדרה", "עססיות", "ותורמסין", "ותניח", "לתוך", "התנור", "ע\"ש", "עם", "חשכה", "ואם", "נתנן", "למוצאי", "שבת", "אסורין", "בכדי", "שיעשו", "כיוצא", "בו", "לא", "ימלא", "נחתום", "חבית", "של", "מים", "ויניח", "לתוך", "התנור", "ע\"ש", "עם", "חשכה", "ואם", "עשה", "כן", "למוצאי", "שבת", "אסורין", "בכדי", "שיעשו", "לימא", "ב\"ש", "היא", "ולא", "ב\"ה", "אפילו", "תימא", "ב\"ה", "גזירה", "שמא", "יחתה", "בגחלים"]

abbrev forbidden4743 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 6 = ["לא", "תמלא", "אשה", "קדרה", "עססיות", "ותורמסין"]) ∧
    (forbidden4743 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 7 = ["ואם", "נתנן", "למוצאי", "שבת", "אסורין", "בכדי", "שיעשו"]) ∧
    (forbidden4743 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PotInOvenBeforeSabbath
