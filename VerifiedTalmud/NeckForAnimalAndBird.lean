import VerifiedTalmud.Catalog
/-! 27b:4–5. The flags mark a bird and Rabbi Eliezer’s reading. As a bird is made fit from the neck, so is an animal. Rabbi Eliezer of the baraita is taken as Rabbi Eliezer ben Hyrcanus. The flags mark a bird and pinching. The verse limits the nape to the pinching of a bird. -/
namespace Talmud.NeckForAnimalAndBird
open Catalog

def paragraph4 : List String := ["ר'", "אליעזר", "אומר", "באיזו", "תורה", "שוותה", "בהמה", "לעוף", "ועוף", "לבהמה", "לומר", "לך", "מה", "עוף", "הכשרו", "מן", "הצואר", "אף", "בהמה", "הכשרה", "מן", "הצואר"]
def paragraph5 : List String := ["אי", "מה", "להלן", "ממול", "עורף", "אף", "כאן", "ממול", "עורף", "ת\"ל", "(ויקרא", "ה,", "ח)", "ומלק", "את", "ראשו", "ממול", "ערפו", "ולא", "יבדיל", "ראשו", "של", "זה", "ממול", "עורף", "ואין", "ראשו", "של", "אחר", "ממול", "עורף"]

def words : List String := paragraph4 ++ paragraph5
abbrev neckRequired (isBird eliezerReading : Bool) : Bool := isBird || eliezerReading
abbrev napeAllowed (isBird pinching : Bool) : Bool := isBird && pinching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 12).take 10 = ["מה", "עוף", "הכשרו", "מן", "הצואר", "אף", "בהמה", "הכשרה", "מן", "הצואר"]) ∧
    (neckRequired false true = true ∧ neckRequired true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 13 = ["ולא", "יבדיל", "ראשו", "של", "זה", "ממול", "עורף", "ואין", "ראשו", "של", "אחר", "ממול", "עורף"]) ∧
    (napeAllowed true true = true ∧ napeAllowed false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NeckForAnimalAndBird
