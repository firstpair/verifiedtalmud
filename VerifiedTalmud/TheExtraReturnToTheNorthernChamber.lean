import VerifiedTalmud.Catalog
/-! 19a:8–11. Rav Pappa introduces opposite chambers at 19a:1. North means sleeping north after immersion in the south. Compare only the additional evening return, with no competing reason. The rejoinder treats added exertion as a possible deterrent. Defeating the objection does not establish where the chamber stood. -/
namespace Talmud.TheExtraReturnToTheNorthernChamber
open Catalog

def paragraph8 : List String := ["ולא", "ידענא", "אי", "לשכת", "פרהדרין", "בצפון", "ולשכת", "בית", "אבטינס", "בדרום", "או", "לשכת", "בית", "אבטינס", "בצפון", "ולשכת", "פרהדרין", "בדרום", "ומסתברא", "דלשכת", "פרהדרין", "בדרום", "הואי"]
def paragraph9 : List String := ["מאי", "טעמא", "מקדים", "קאי", "ומיסך", "את", "רגליו", "וטביל", "ואזיל", "לצפון", "יגמר.", "חפינה", "ואתי", "לבית", "המקדש", "ועביד", "עבודה", "כולי", "יומא", "לבהדי", "פניא", "מדו", "עליה", "והדר", "אזיל", "לדרום", "וטביל", "ונייח"]
def paragraph10 : List String := ["דאי", "אמרת", "לשכת", "פרהדרין", "בצפון", "מקדים", "קאי", "ומיסך", "רגליו", "ואזיל", "לדרום", "וטביל", "וגמר", "חפינה", "ואתי", "לבית", "המקדש", "ועביד", "עבודה", "כוליה", "יומא", "להדי", "פניא", "מדו", "עליה", "והדר", "אזיל", "לדרום", "וטביל", "ובעי", "מהדר", "ומיזל", "לצפון", "ומינח", "ומי", "טרח", "מטרחינן", "ליה", "כולי", "האי"]
def paragraph11 : List String := ["אלמה", "לא", "מטרחינן", "ליה", "טפי", "דאי", "צדוקי", "הוא", "ליפרוש"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context19ap1 : List String := ["גמ׳", "תנא", "ללמדו", "חפינה", "אמר", "רב", "פפא", "שתי", "לשכות", "היו", "לו", "לכ\"ג", "אחת", "לשכת", "פרהדרין", "ואחת", "לשכת", "בית", "אבטינס", "אחת", "בצפון", "ואחת", "בדרום", "אחת", "בצפון", "דתנן", "ו'", "לשכות", "היו", "בעזרה", "ג'", "בצפון", "וג'", "בדרום"]
abbrev plausible1981 (north avoidExtra deterrent : Bool) := !north || !avoidExtra || deterrent
def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context19ap1.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 5 = ["ומסתברא", "דלשכת", "פרהדרין", "בדרום", "הואי"] ∧
     (words.drop 46).take 5 = ["והדר", "אזיל", "לדרום", "וטביל", "ונייח"] ∧
     (words.drop 80).take 5 = ["ובעי", "מהדר", "ומיזל", "לצפון", "ומינח"]) ∧
    (plausible1981 false a false ≠ plausible1981 true a false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (n a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 85).take 6 = ["ומי", "טרח", "מטרחינן", "ליה", "כולי", "האי"] ∧
     (words.drop 91).take 9 = ["אלמה", "לא", "מטרחינן", "ליה", "טפי", "דאי", "צדוקי", "הוא", "ליפרוש"]) ∧
    (plausible1981 n a false ≠ plausible1981 n a true ↔ n = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases a <;> decide

end Talmud.TheExtraReturnToTheNorthernChamber
