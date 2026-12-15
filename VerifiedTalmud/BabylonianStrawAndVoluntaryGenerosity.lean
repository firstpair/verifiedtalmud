import VerifiedTalmud.Catalog
/-! 103b:9. True for custom means a customary share. Rav Yosef describes the setting with no such entitlement. Compare a voluntary gift with the normal distribution in a different locality. -/
namespace Talmud.BabylonianStrawAndVoluntaryGenerosity
open Catalog

def words : List String := ["כשם", "שחולקין", "בתבואה", "כך", "חולקין", "בתבן", "ובקש:", "אמר", "רב", "יוסף", "בבבל", "נהיגו", "דלא", "יהיבי", "תיבנא", "לאריסא", "למאי", "נפקא", "מינה", "דאי", "איכא", "איניש", "דיהיב", "עין", "יפה", "הוא", "ולא", "גמרינן", "מיניה"]

abbrev receives (custom generous : Bool) := custom || generous

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 7).take 9 = ["אמר", "רב", "יוסף", "בבבל", "נהיגו", "דלא", "יהיבי", "תיבנא", "לאריסא"] ∧
     (words.drop 19).take 7 = ["דאי", "איכא", "איניש", "דיהיב", "עין", "יפה", "הוא"]) ∧
    (receives false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 23).take 6 = ["עין", "יפה", "הוא", "ולא", "גמרינן", "מיניה"]) ∧
    (receives false true = receives true false ∧ receives false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BabylonianStrawAndVoluntaryGenerosity
