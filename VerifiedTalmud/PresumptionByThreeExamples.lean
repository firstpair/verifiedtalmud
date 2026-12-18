import VerifiedTalmud.Catalog
/-! 64b:23. Marriage, lashings and cycles. After a repeat he is confined; it follows marriage in the list. -/
namespace Talmud.PresumptionByThreeExamples
open Catalog

def words : List String := ["נישואין", "הא", "דאמרן", "מלקיות", "דתנן", "מי", "שלקה", "ושנה", "ב\"ד", "כונסין", "אותו", "לכיפה", "ומאכילין", "אותו", "שעורים", "עד", "שתהא", "כריסו", "נבקעת", "וסתות", "דתנן", "אין", "האשה"]

abbrev examples2585 : List String := ["marriage","lashings","menstrual cycles"]

theorem textualCase  :
    ((words.drop 0).take 8 = ["נישואין", "הא", "דאמרן", "מלקיות", "דתנן", "מי", "שלקה", "ושנה"]) ∧
    (examples2585.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["ב\"ד", "כונסין", "אותו", "לכיפה", "ומאכילין", "אותו", "שעורים"]) ∧
    (examples2585[1]? = some "lashings") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionByThreeExamples
