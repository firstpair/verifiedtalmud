import VerifiedTalmud.Catalog
/-! 51b:4–5. The second flag marks a sale as against a gift. Rabbi Elazar, and Rabbi Yoḥanan as reported by Ravin, deny the husband the produce in both cases. Rav’s grandsons Rabban Ukva and Rabban Neḥemya have no catalog entry. -/
namespace Talmud.FieldSoldToAWife
open Catalog

def paragraph4 : List String := ["אמר", "רב", "המוכר", "שדה", "לאשתו", "קנתה", "והבעל", "אוכל", "פירות", "במתנה", "קנתה", "ואין", "הבעל", "אוכל", "פירות", "ורבי", "אלעזר", "אמר", "אחד", "זה", "ואחד", "זה", "קנתה", "ואין", "הבעל", "אוכל", "פירות"]
def paragraph5 : List String := ["עבד", "רב", "חסדא", "עובדא", "כרבי", "אלעזר", "אמרו", "ליה", "רבן", "עוקבא", "ורבן", "נחמיה", "בני", "בנתיה", "דרב", "לרב", "חסדא", "שביק", "מר", "רברבי", "ועביד", "כזוטרי", "א\"ל", "ואנא", "נמי", "כרברבי", "עבדי", "דכי", "אתא", "רבין", "אמר", "ר'", "יוחנן", "אחד", "זה", "ואחד", "זה", "קנתה", "ואין", "הבעל", "אוכל", "פירות"]

def words : List String := paragraph4 ++ paragraph5
abbrev husbandEats (followsRav sale : Bool) := followsRav && sale

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "המוכר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 15).take 4 = ["ורבי", "אלעזר", "אמר", "אחד"]) else
  if p = «rav-chisda» then decide ((words.drop 27).take 4 = ["עבד", "רב", "חסדא", "עובדא"]) else
  if p = «ravin» then decide ((words.drop 55).take 3 = ["אתא", "רבין", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 4 = ["אמר", "ר'", "יוחנן", "אחד"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 6 = ["במתנה", "קנתה", "ואין", "הבעל", "אוכל", "פירות"]) ∧
    (husbandEats true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 6 = ["עבד", "רב", "חסדא", "עובדא", "כרבי", "אלעזר"]) ∧
    (husbandEats false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FieldSoldToAWife
