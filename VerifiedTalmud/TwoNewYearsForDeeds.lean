import VerifiedTalmud.Catalog
/-! 10a:5–6. Number Nisan as one and Tishrei as seven. Let s be the month from which deeds are dated. The difficulty is that Rav Ḥisda’s explanation is attached to both. -/
namespace Talmud.TwoNewYearsForDeeds
open Catalog

def paragraph5 : List String := ["אמר", "רבינא", "מתניתין", "נמי", "דיקא", "דתנן", "באחד", "בניסן", "ר\"ה", "למלכים", "ולרגלים", "ואמרינן", "למלכים", "למאי", "הלכתא", "אמר", "רב", "חסדא", "לשטרות"]
def paragraph6 : List String := ["ותנן", "באחד", "בתשרי", "ר\"ה", "לשנים", "ולשמיטין", "ואמרינן", "לשנים", "למאי", "הלכתא", "ואמר", "רב", "חסדא", "לשטרות", "קשיא", "שטרות", "אהדדי"]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 17).take 1 = ["חסדא"]) else
  false

theorem textualCase (n t : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 7 = ["למלכים", "למאי", "הלכתא", "אמר", "רב", "חסדא", "לשטרות"]) ∧
    (n = 1 → t = 7 → n ≠ t ∧ t - n = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s n t : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 20).take 2 = ["באחד", "בתשרי"] ∧
     (words.drop 33).take 3 = ["קשיא", "שטרות", "אהדדי"]) ∧
    ((s = n ∨ s = t) → n ≠ t → ¬ (s = n ∧ s = t)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoNewYearsForDeeds
