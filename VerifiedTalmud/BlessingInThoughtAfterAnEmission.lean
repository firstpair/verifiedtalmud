import VerifiedTalmud.Catalog
/-! 22a:1. The first flag marks a seminal emission, the second that the woman also saw menstrual blood. One who only had an emission must immerse; one who also saw blood need not. The first flag marks the one who had an emission, the second a blessing spoken aloud. Rabbi Yehuda’s “recites a blessing” is read as contemplating it in thought. Rabbi Yehuda is named only in the English. -/
namespace Talmud.BlessingInThoughtAfterAnEmission
open Catalog

def words : List String := ["משמשת", "וראתה", "נדה", "אינה", "צריכה", "טבילה", "אבל", "בעל", "קרי", "גרידא", "מחייב", "לא", "תימא", "מברך", "אלא", "מהרהר"]

abbrev needsImmersion (emission menstruated : Bool) := emission && !menstruated
abbrev blessesAloud (baalKeri aloud : Bool) := !baalKeri || !aloud

theorem textualCase (m : Bool) :
    ((words.drop 0).take 6 = ["משמשת", "וראתה", "נדה", "אינה", "צריכה", "טבילה"]) ∧
    (needsImmersion true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    ((words.drop 11).take 5 = ["לא", "תימא", "מברך", "אלא", "מהרהר"]) ∧
    (blessesAloud true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BlessingInThoughtAfterAnEmission
