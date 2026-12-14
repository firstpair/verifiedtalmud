import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100b:7–8. Count the error about relatives and the error about the day. Rav Yosef counts two. Abaye and Rava add one each. -/
namespace Talmud.StandingAndSittingErrors
open Catalog

def paragraph7 : List String := ["אחתיה", "דרמי", "בר", "פפא", "הוה", "נסיבא", "ליה", "לרב", "אויא", "שכיבא", "עבד", "לה", "מעמד", "ומושב", "א\"ר", "יוסף", "טעה", "בתרתי", "טעה", "שאין", "עושין", "אלא", "בקרובים", "והוא", "עבד", "אפילו", "ברחוקים", "וטעה", "שאין", "עושין", "אלא", "ביום", "ראשון", "והוא", "עבד", "ביום", "שני"]
def paragraph8 : List String := ["אביי", "אמר", "בהא", "נמי", "טעה", "שאין", "עושין", "אלא", "בבית", "הקברות", "והוא", "עשה", "בעיר", "רבא", "אמר", "בהא", "נמי", "טעה", "שאין", "עושין", "אלא", "במקום", "שנהגו", "והתם", "לא", "נהוג"]

def words : List String := paragraph7 ++ paragraph8


def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 8).take 1 = ["אויא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 1 = ["יוסף"]) else
  if p = «abaye» then decide ((words.drop 37).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 50).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 2 = ["טעה", "בתרתי"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j a r : Nat) :
    (inPassage «rav-avya» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 42).take 5 = ["שאין", "עושין", "אלא", "בבית", "הקברות"] ∧
     (words.drop 55).take 5 = ["שאין", "עושין", "אלא", "במקום", "שנהגו"]) ∧
    (j = 2 → a = 1 → r = 1 → j + a + r = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.StandingAndSittingErrors
