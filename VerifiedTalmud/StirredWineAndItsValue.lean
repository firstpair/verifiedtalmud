import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 58a:1–2. So that people would not come and disturb them. The order is given to his attendant Rav Elyakim, who has no catalog entry. The patronymic is abbreviated in the text. He had allowed benefit apart from the value of that wine; the value of that wine itself he had not allowed. -/
namespace Talmud.StirredWineAndItsValue
open Catalog

def paragraph1 : List String := ["איקלע", "רב", "הונא", "בריה", "דר\"נ", "למחוזא", "א\"ל", "רבא", "לרב", "אליקים", "שמעיה", "טרוק", "טרוק", "גלי", "דלא", "ניתו", "אינשי", "דניטריד"]
def paragraph2 : List String := ["על", "לגביה", "א\"ל", "כי", "האי", "גוונא", "מאי", "א\"ל", "אסור", "אפילו", "בהנאה", "והא", "מר", "הוא", "דאמר", "שיכשך", "אין", "עושה", "יין", "נסך", "אימר", "דאמרי", "אנא", "לבר", "מדמיה", "דההוא", "חמרא", "דמי", "דההוא", "חמרא", "מי", "אמרי"]

def words : List String := paragraph1 ++ paragraph2
abbrev disturbed (gatesOpen peopleCome : Bool) := gatesOpen && peopleCome
abbrev benefitAllowed (onlyStirred valueOfThatWine : Bool) := onlyStirred && !valueOfThatWine

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-nahman» then decide ((words.drop 1).take 3 = ["רב", "הונא", "בריה"]) else
  if p = «rava» then decide ((words.drop 7).take 3 = ["רבא", "לרב", "אליקים"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna-b-rav-nahman» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 7 = ["טרוק", "טרוק", "גלי", "דלא", "ניתו", "אינשי", "דניטריד"]) ∧
    (disturbed g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-huna-b-rav-nahman» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 3 = ["אסור", "אפילו", "בהנאה"] ∧
     (words.drop 41).take 4 = ["לבר", "מדמיה", "דההוא", "חמרא"]) ∧
    (benefitAllowed true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.StirredWineAndItsValue
