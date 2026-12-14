import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7a:1–2. A true flag marks an animal that is certainly the tenth. The verse speaks of what becomes holy, not of what is holy already. Ravina, whom he addresses, is not named here because several bear the name. -/
namespace Talmud.CertainTenthNotDoubtful
open Catalog

def paragraph1 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "עשירי", "ודאי", "אמר", "רחמנא", "ולא", "עשירי", "ספק", "הכא", "נמי", "עשירי", "ודאי", "אמר", "רחמנא", "ולא", "עשירי", "ספק"]
def paragraph2 : List String := ["א\"ל", "רב", "אחא", "מדפתי", "לרבינא", "מאי", "ספיקות", "אילימא", "ספק", "בכורות", "(ויקרא", "כז,", "ט)", "יהיה", "קדש", "אמר", "רחמנא", "ולא", "שכבר", "קדוש"]

def words : List String := paragraph1 ++ paragraph2
abbrev countsAsTenth (certain : Bool) := certain
abbrev becomesHoly (alreadyHoly : Bool) := !alreadyHoly

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 23).take 2 = ["אחא", "מדפתי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 5).take 7 = ["עשירי", "ודאי", "אמר", "רחמנא", "ולא", "עשירי", "ספק"]) ∧
    (countsAsTenth c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-of-difti» = true ∧
     (words.drop 34).take 7 = ["יהיה", "קדש", "אמר", "רחמנא", "ולא", "שכבר", "קדוש"]) ∧
    (becomesHoly a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CertainTenthNotDoubtful
