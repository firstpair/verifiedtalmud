import VerifiedTalmud.Catalog
/-! 41a:9. The flag says whether into a vessel. Permitted. -/
namespace Talmud.NotSlaughterIntoSeas
open Catalog

def words : List String := ["מתני׳", "אין", "שוחטין", "לא", "לתוך", "ימים", "ולא", "לתוך", "נהרות", "ולא", "לתוך", "כלים", "אבל", "שוחט", "הוא", "לתוך", "עוגה", "של", "מים", "ובספינה", "על", "גבי", "כלים", "אין", "שוחטין", "לגומא", "כל", "עיקר", "אבל", "עושה", "גומא", "בתוך", "ביתו", "בשביל", "שיכנס", "הדם", "לתוכה", "ובשוק", "לא", "יעשה", "כן", "שלא"]

abbrev permitted5148 (vessel : Bool) : Bool := !vessel

theorem textualCase  :
    ((words.drop 1).take 11 = ["אין", "שוחטין", "לא", "לתוך", "ימים", "ולא", "לתוך", "נהרות", "ולא", "לתוך", "כלים"]) ∧
    (permitted5148 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["אבל", "שוחט", "הוא", "לתוך", "עוגה", "של", "מים"]) ∧
    (permitted5148 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotSlaughterIntoSeas
