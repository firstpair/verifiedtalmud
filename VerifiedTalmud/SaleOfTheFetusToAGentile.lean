import VerifiedTalmud.Catalog
/-! 2b:12–14. The first flag chooses the first side of the dilemma; the others say the animal leaves his ownership entirely and that the sale may be confused with selling a whole animal. On the first side only the complete separation of a damaged animal is forbidden; on the second, a sale open to confusion is forbidden as well. They object to Rabbi Yehuda that the damaged animal is bred and gives birth: the concern is its offspring, whether or not the animal is damaged. -/
namespace Talmud.SaleOfTheFetusToAGentile
open Catalog

def paragraph12 : List String := ["תיבעי", "לרבנן", "עד", "כאן", "לא", "קאסרי", "רבנן", "אלא", "בשבורה", "דפסקה", "מיניה", "אבל", "שלמה", "דלא", "פסקה", "מיניה", "שרו"]
def paragraph13 : List String := ["או", "דלמא", "ומה", "שבורה", "דלא", "אתיא", "לאיחלופי", "אסרי", "וכל", "שכן", "שלמה", "דאתיא", "לאיחלופי"]
def paragraph14 : List String := ["וטעמא", "דרבנן", "משום", "הכי", "הוא", "והתניא", "אמרו", "לו", "לרבי", "יהודה", "והלא", "מרביעין", "עליה", "ויולדת", "אלמא", "משום", "עובריה", "הוא"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev rabbisForbid (firstReading separated confusable : Bool) : Bool := if firstReading then separated else (separated || confusable)
abbrev reasonIsOffspring (bears damaged : Bool) : Bool := bears
abbrev addressee : Person := «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 38).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["אבל", "שלמה", "דלא", "פסקה", "מיניה", "שרו"]) ∧
    (rabbisForbid true s c = s ∧ (rabbisForbid false s c = true ↔ s = true ∨ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 4 = ["והלא", "מרביעין", "עליה", "ויולדת"]) ∧
    (addressee = «rabbi-yehudah-b-ilai» ∧ reasonIsOffspring true d = true ∧ reasonIsOffspring false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SaleOfTheFetusToAGentile
