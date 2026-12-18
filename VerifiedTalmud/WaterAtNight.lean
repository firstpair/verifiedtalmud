import VerifiedTalmud.Catalog
/-! 112a:5. The flags say whether it is night and whether the water comes from a river or pond. Both conditions are needed. -/
namespace Talmud.WaterAtNight
open Catalog

def words : List String := ["ת\"ר", "לא", "ישתה", "אדם", "מים", "לא", "מן", "הנהרות", "ולא", "מן", "האגמים", "בלילה", "ואם", "שתה", "דמו", "בראשו", "מפני", "הסכנה", "מאי", "סכנה", "סכנת", "שברירי", "ואי", "צחי", "מאי", "תקנתיה", "אי", "איכא", "איניש", "בהדיה", "לימא", "ליה", "פלניא", "בר", "פלנתא", "צחינא", "מיא", "ואי", "לא", "(נימא)", "איהו", "לנפשיה", "פלניא", "אמרה", "לי", "אימי", "איזדהר", "משברירי", "שברירי", "ברירי", "רירי", "ירי", "רי", "צחינא", "מיא", "בכסי", "חיורי:"]

abbrev danger2284 (night river : Bool) := night && river

theorem textualCase  :
    ((words.drop 1).take 11 = ["לא", "ישתה", "אדם", "מים", "לא", "מן", "הנהרות", "ולא", "מן", "האגמים", "בלילה"]) ∧
    (danger2284 true true = true ∧ danger2284 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n r : Bool) :
    ((words.drop 12).take 6 = ["ואם", "שתה", "דמו", "בראשו", "מפני", "הסכנה"]) ∧
    (danger2284 n r = true ↔ n = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases r <;> decide

end Talmud.WaterAtNight
