import VerifiedTalmud.Catalog
/-! 27b:15–16. Like particular. Land offspring. -/
namespace Talmud.GeneralParticularTithe
open Catalog

def paragraph15 : List String := ["והני", "תנאי", "דרשי", "כללי", "ופרטי", "דתניא", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "כלל", "בבקר", "ובצאן", "וביין", "ובשכר", "פרט", "ובכל", "אשר", "תשאלך", "נפשך", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "פרי", "מפרי", "וגידולי", "קרקע", "אף", "כל", "פרי", "מפרי", "וגידולי", "קרקע"]
def paragraph16 : List String := ["ותניא", "אידך", "מה", "הפרט", "מפורש", "ולד", "ולדות", "הארץ", "אף", "כל", "ולד", "ולדות", "הארץ"]

def words : List String := paragraph15 ++ paragraph16
abbrev like5352 : Bool := true

theorem textualCase  :
    ((words.drop 24).take 9 = ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]) ∧
    (like5352 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 5 = ["אף", "כל", "ולד", "ולדות", "הארץ"]) ∧
    (like5352 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralParticularTithe
