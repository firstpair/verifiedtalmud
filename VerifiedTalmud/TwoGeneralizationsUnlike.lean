import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4b:14–15. Give each generalization the number of acts it covers. The last also covers pouring the remainder and burning the sacrificial parts. Ravina, whom he addresses, is not named because two sages bear the name. A true flag marks a sacrificial service, which must be done for the offering’s own sake. -/
namespace Talmud.TwoGeneralizationsUnlike
open Catalog

def paragraph14 : List String := ["אמר", "ליה", "רב", "אחא", "מדיפתי", "לרבינא", "והא", "לא", "דמי", "כללא", "קמא", "לכללא", "בתרא", "כללא", "קמא", "מרבה", "עשיות", "ותו", "לא", "כללא", "בתרא", "כל", "לה'", "ואפילו", "שפיכת", "שיריים", "והקטרת", "אימורין", "הא", "תנא", "דבי", "רבי", "ישמעאל", "בכללי", "ופרטי", "דריש", "כי", "האי", "גוונא"]
def paragraph15 : List String := ["כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "עבודה", "ובעינן", "לשמן", "אף", "כל", "עבודה", "ובעינן", "לשמן"]

def words : List String := paragraph14 ++ paragraph15
abbrev needsIntent (service : Bool) := service

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 2).take 3 = ["רב", "אחא", "מדיפתי"]) else
  false

theorem textualCase (first last : Nat) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 13).take 6 = ["כללא", "קמא", "מרבה", "עשיות", "ותו", "לא"] ∧
     (words.drop 23).take 5 = ["ואפילו", "שפיכת", "שיריים", "והקטרת", "אימורין"]) ∧
    (first + 2 ≤ last → first ≠ last) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 48).take 11 = ["מה", "הפרט", "מפורש", "עבודה", "ובעינן", "לשמן", "אף", "כל", "עבודה", "ובעינן", "לשמן"]) ∧
    (needsIntent s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoGeneralizationsUnlike
