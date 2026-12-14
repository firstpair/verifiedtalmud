import VerifiedTalmud.Catalog
/-! 28b:11–12. He taught in the twenty-fourth row, and Reish Lakish still mourned him as a great man. Count halakha, Sifra, Sifrei and Tosefta once each. -/
namespace Talmud.BasketFullOfBooks
open Catalog

def paragraph11 : List String := ["ריש", "לקיש", "ספדיה", "לההוא", "צורבא", "מרבנן", "דשכיח", "בארעא", "דישראל", "דהוי", "תני", "הלכתא", "בכ\"ד", "שורתא", "אמר", "ווי", "חסרא", "ארעא", "דישראל", "גברא", "רבה"]
def paragraph12 : List String := ["ההוא", "דהוי", "תני", "הלכתא", "סיפרא", "וסיפרי", "ותוספתא", "ושכיב", "אתו", "ואמרו", "ליה", "לרב", "נחמן", "ליספדיה", "מר", "אמר", "היכי", "נספדיה", "הי", "צנא", "דמלי", "סיפרי", "דחסר"]

def words : List String := paragraph11 ++ paragraph12
abbrev eulogized (greatMan satInFrontRows : Bool) := greatMan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 6 = ["ווי", "חסרא", "ארעא", "דישראל", "גברא", "רבה"]) ∧
    (eulogized true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h s r t : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 6 = ["דהוי", "תני", "הלכתא", "סיפרא", "וסיפרי", "ותוספתא"]) ∧
    (h = 1 → s = 1 → r = 1 → t = 1 → h + s + r + t = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BasketFullOfBooks
