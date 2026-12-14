import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5a:17–18. Rabbi Zeira objects that the person who received rainwater did not lift it. The flags record lifting and placing. Taking the water from the top of a wall is offered as the lifting. The following discussion asks whether the water had come to rest there. -/
namespace Talmud.RainwaterLiftingObjection
open Catalog

def paragraph17 : List String := ["א\"ר", "אבין", "א\"ר", "יוחנן", "הכניס", "ידו", "לתוך", "חצר", "חבירו", "וקיבל", "מי", "גשמים", "והוציא", "חייב", "מתקיף", "לה", "ר'", "זירא", "מה", "לי", "הטעינו", "חבירו", "מה", "לי", "הטעינו", "שמים", "איהו", "לא", "עביד", "עקירה", "לא", "תימא", "קיבל", "אלא", "קלט", "והא", "בעינן", "עקירה", "מעל", "גבי", "מקום", "ד'", "וליכא"]
def paragraph18 : List String := ["אמר", "רבי", "חייא", "ברי'", "דרב", "הונא", "כגון", "שקלט", "מעל", "גבי", "הכותל", "על", "גבי", "כותל", "נמי", "והא", "לא", "נח", "כדאמר", "רבאבכותל", "משופע", "הכא", "נמי", "בכותל", "משופע", "והיכא", "איתמר", "דרבא", "אהא", "דתנן"]

def words : List String := paragraph17 ++ paragraph18
abbrev liable (lifted placed : Bool) := lifted && placed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-zera» then decide ((words.drop 17).take 1 = ["זירא"]) else
  if p = «rav-hiyya-b-rav-huna» then decide ((words.drop 43).take 3 = ["אמר", "רבי", "חייא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 26).take 4 = ["איהו", "לא", "עביד", "עקירה"]) ∧
    (liable false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (l p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-hiyya-b-rav-huna» = true ∧
     (words.drop 49).take 5 = ["כגון", "שקלט", "מעל", "גבי", "הכותל"]) ∧
    (liable l p = true ↔ l = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> decide

end Talmud.RainwaterLiftingObjection
