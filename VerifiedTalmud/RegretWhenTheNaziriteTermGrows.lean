import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9b:8–10. Hold the connection with sin fixed for both guilt offerings. Test the additional concern of regret following an extended nazirite term. Assume the original term remains unchanged. The test concerns this reason for regret alone. -/
namespace Talmud.RegretWhenTheNaziriteTermGrows
open Catalog

def paragraph8 : List String := ["מתקיף", "לה", "רבי", "מני", "מאי", "שנא", "אשם", "נזיר", "טמא", "דלא", "אכל", "דאתי", "על", "חטא", "כל", "אשמות", "נמי", "לא", "ליכול", "דעל", "חטא", "אתו"]
def paragraph9 : List String := ["אמר", "ליה", "רבי", "יונה", "היינו", "טעמא", "כשהן", "תוהין", "נוזרין", "וכשהן", "מטמאין", "ורבין", "עליהן", "ימי", "נזירות", "מתחרטין", "בהן", "ונמצאו", "מביאין", "חולין", "לעזרה"]
def paragraph10 : List String := ["אי", "הכי", "אפילו", "נזיר", "טהור", "נמי", "נזיר", "טהור", "לא", "דאמודי", "אמיד", "נפשיה", "דיכול", "לנדור"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev specialConcern (impure extended regrets : Bool) := impure && extended && regrets

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mani-nedarim» then decide ((words.drop 2).take 2 = ["רבי", "מני"]) else
  if p = «rabbi-yonah» then decide ((words.drop 24).take 2 = ["רבי", "יונה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-mani-nedarim» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רבי", "מני"] ∧
     (words.drop 14).take 8 = ["כל", "אשמות", "נמי", "לא", "ליכול", "דעל", "חטא", "אתו"] ∧
     (words.drop 22).take 4 = ["אמר", "ליה", "רבי", "יונה"] ∧
     (words.drop 33).take 6 = ["ורבין", "עליהן", "ימי", "נזירות", "מתחרטין", "בהן"]) ∧
    (specialConcern true true true = true ∧ specialConcern false false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-mani-nedarim» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 49).take 8 = ["נזיר", "טהור", "לא", "דאמודי", "אמיד", "נפשיה", "דיכול", "לנדור"]) ∧
    (specialConcern false false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RegretWhenTheNaziriteTermGrows
