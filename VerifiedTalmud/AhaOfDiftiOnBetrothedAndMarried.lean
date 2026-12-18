import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:8–10. Rav Aḥa of Difti asks Ravina what difficulty Rabbi Zeira could have if the stoning cases are learned from “they shall be put to death.” The flag marks a question about stoning. Since the Torah says a betrothed woman is stoned, a married woman is not; her penalty is strangulation. -/
namespace Talmud.AhaOfDiftiOnBetrothedAndMarried
open Catalog

def paragraph8 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "ואי", "במות", "יומתו", "גמרי", "מאי", "קא", "קשיא", "ליה"]
def paragraph9 : List String := ["אילימא", "אשת", "איש", "קא", "קשיא", "ליה", "למיתי", "ולמיגמר", "מות", "יומת", "מאוב", "וידעוני", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]
def paragraph10 : List String := ["מדאמר", "רחמנא", "ארוסה", "בסקילה", "מכלל", "דנשואה", "לאו", "בסקילה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev asks (p : Person) (aboutStoning : Bool) : Bool := decide (p = «rav-aha-of-difti») && aboutStoning
abbrev penaltyFor (betrothed married : Bool) : String := if betrothed then "stoning" else if married then "strangulation" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 3 = ["רב", "אחא", "מדפתי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph8.drop 5).take 1 = ["לרבינא"]) else
  if p = «rav-zera» then decide ((paragraph8.drop 10).take 4 = ["מאי", "קא", "קשיא", "ליה"]) else
  false

theorem textualCase (s : Bool) :
    (participant «ravina-unspecified» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rav-aha-of-difti» = true ∧
     (words.drop 0).take 14 = ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "ואי", "במות", "יומתו", "גמרי", "מאי", "קא", "קשיא", "ליה"]) ∧
    (asks «rav-aha-of-difti» s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (participant «ravina-unspecified» = true ∧
     participant «rav-zera» = true) ∧
    ((inPassage «rav-aha-of-difti» = true ∧
     (words.drop 32).take 8 = ["מדאמר", "רחמנא", "ארוסה", "בסקילה", "מכלל", "דנשואה", "לאו", "בסקילה"]) ∧
    (penaltyFor true false = "stoning" ∧ penaltyFor false true = "strangulation")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AhaOfDiftiOnBetrothedAndMarried
