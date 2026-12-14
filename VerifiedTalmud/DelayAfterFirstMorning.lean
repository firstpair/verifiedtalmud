import VerifiedTalmud.Catalog
/-! 110b:15–16. Code that prohibition as zero and the prohibition against delay as one. Rav Yosef supplies the verse for it. -/
namespace Talmud.DelayAfterFirstMorning
open Catalog

def paragraph15 : List String := ["ת\"ר", "ממשמע", "שנאמר", "לא", "תלין", "פעולת", "שכיר", "אתך", "איני", "יודע", "שעד", "בקר", "מה", "ת\"ל", "עד", "בקר", "מלמד", "שאינו", "עובר", "אלא", "עד", "בקר", "ראשון", "בלבד"]
def paragraph16 : List String := ["מכאן", "ואילך", "מאי", "אמר", "רב", "עובר", "משום", "בל", "תשהא", "אמר", "רב", "יוסף", "מאי", "קראה", "(משלי", "ג,", "כח)", "אל", "תאמר", "לרעך", "לך", "ושוב", "ומחר", "אתן", "ויש", "אתך"]

def words : List String := paragraph15 ++ paragraph16
abbrev rule (afterFirstMorning : Bool) : Nat := if afterFirstMorning then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 27).take 3 = ["אמר", "רב", "עובר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 35).take 1 = ["יוסף"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 19).take 5 = ["אלא", "עד", "בקר", "ראשון", "בלבד"]) ∧
    (rule a = 0 ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 29).take 4 = ["עובר", "משום", "בל", "תשהא"]) ∧
    (rule true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DelayAfterFirstMorning
