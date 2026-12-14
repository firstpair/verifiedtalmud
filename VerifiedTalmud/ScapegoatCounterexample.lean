import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:2–3. The flag is whether the place of the discharge counts as a fountain. The scapegoat causes impurity to others and is itself pure. -/
namespace Talmud.ScapegoatCounterexample
open Catalog

def paragraph2 : List String := ["ומדאיצטריך", "קרא", "לרבויי", "בראייה", "שניה", "שמע", "מינה", "מקום", "זיבה", "לאו", "מעין", "הוא"]
def paragraph3 : List String := ["אמר", "ליה", "רב", "יהודה", "מדסקרתא", "לרבא", "ממאי", "דילמא", "לעולם", "אימא", "לך", "בזב", "גרידא", "ודקאמרת", "לאחרים", "גורם", "טומאה", "לעצמו", "לא", "כל", "שכן", "שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור"]

def words : List String := paragraph2 ++ paragraph3
abbrev verseNeeded (sourceIsAFountain : Bool) := !sourceIsAFountain
abbrev selfImpure (causesOthers scapegoatLike : Bool) := causesOthers && !scapegoatLike

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 15).take 2 = ["יהודה", "מדסקרתא"]) else
  if p = «rava» then decide ((words.drop 17).take 1 = ["לרבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 5 = ["מקום", "זיבה", "לאו", "מעין", "הוא"]) ∧
    (verseNeeded f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 9 = ["שעיר", "המשתלח", "יוכיח", "שגורם", "טומאה", "לאחרים", "והוא", "עצמו", "טהור"]) ∧
    (selfImpure true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScapegoatCounterexample
