import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 45b:1–2. Offering 1 is a bull, 2 a male goat, 0 a commoner’s offering. If one followed only the time of awareness, the anointed priest would bring a bull and the king a goat, as they are now. Rabbi Yoḥanan told the tanna to teach that she is stoned, though she is now an adult. Rabbi Il’a: “the young woman” means one who was a young woman when she sinned. The first flag marks being a young woman at the sin, the second being an adult now. -/
namespace Talmud.OfferingByPresentStatus
open Catalog

def paragraph1 : List String := ["אימור", "דשמעינן", "ליה", "לר\"ש", "דאזיל", "אף", "בתר", "ידיעה", "דאזיל", "בתר", "ידיעה", "ולא", "אזיל", "בתר", "חטאה", "מי", "שמעת", "ליה", "א\"כ", "לייתי", "קרבן", "כי", "דהשתא", "משוח", "פר", "ונשיא", "שעיר"]
def paragraph2 : List String := ["האמר", "ליה", "ר'", "יוחנן", "לתנא", "תני", "תידון", "בסקילה", "ואמאי", "נערה", "המאורסה", "אמר", "רחמנא", "והא", "בוגרת", "היא", "א\"ר", "אילעא", "אמר", "קרא", "הנערה", "הנערה", "שהיתה", "כבר"]

def words : List String := paragraph1 ++ paragraph2
abbrev offering (anointedNow kingNow : Bool) : Nat := if anointedNow then 1 else if kingNow then 2 else 0
abbrev stoned (naaraAtSin adultNow : Bool) : Bool := naaraAtSin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["יוחנן", "לתנא"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 44).take 3 = ["אילעא", "אמר", "קרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 21).take 6 = ["כי", "דהשתא", "משוח", "פר", "ונשיא", "שעיר"]) ∧
    (offering true false = 1 ∧ offering false true = 2 ∧ offering false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     (words.drop 48).take 3 = ["הנערה", "שהיתה", "כבר"]) ∧
    (stoned true a = true ∧ stoned false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OfferingByPresentStatus
