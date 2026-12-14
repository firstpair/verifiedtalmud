import VerifiedTalmud.Catalog
/-! 35b:5. Check the three category labels in their transmitted order. The next token repeats the first category instead of adding a fourth category. -/
namespace Talmud.BiviThreeCategories
open Catalog

def words : List String := ["אלא", "מעתה", "לרבי", "יוחנן", "זאת", "תורת", "היולדת", "וגו'", "(ויקרא", "יג,", "יב)", "בין", "קטנה", "ובין", "גדולה", "קטנה", "בת", "לידה", "היא", "והא", "תני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "שלוש", "נשים", "משמשות", "במוך", "קטנה", "ומעוברת", "ומניקה", "קטנה", "שמא", "תתעבר", "ותמות"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def listed := (words.drop 30).take 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 25).take 1 = ["נחמן"]) else
  if p = «rav-bivi» then decide ((words.drop 22).take 1 = ["ביבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-bivi» = true ∧
     (words.drop 26).take 4 = ["שלוש", "נשים", "משמשות", "במוך"] ∧
     (words.drop 30).take 3 = ["קטנה", "ומעוברת", "ומניקה"]) ∧
    (listed.map letters = ["קטנה","ומעוברת","ומניקה"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-bivi» = true ∧
     (words.drop 33).take 4 = ["קטנה", "שמא", "תתעבר", "ותמות"]) ∧
    (letters (words.getD 33 "") = letters (listed.headD "") ∧ 33 = 30 + listed.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BiviThreeCategories
