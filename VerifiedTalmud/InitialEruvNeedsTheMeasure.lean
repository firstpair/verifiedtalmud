import VerifiedTalmud.Catalog
/-! 46b:3–4. One might think the leniency holds only for remnants of an eruv, not for a new one; flags: a new eruv, a remnant. Rabbi Yosei: the measure applies to a new eruv; a remnant suffices in any amount. -/
namespace Talmud.InitialEruvNeedsTheMeasure
open Catalog

def paragraph3 : List String := ["רב", "אשי", "אמר", "איצטריך", "ס\"ד", "אמינא", "הני", "מילי", "בשיורי", "עירוב", "אבל", "בתחילת", "עירוב", "אימא", "לא"]
def paragraph4 : List String := ["ומנא", "תימרא", "דשני", "לן", "בין", "שיורי", "עירוב", "לתחילת", "עירוב", "דתנן", "א\"ר", "יוסי", "במה", "דברים", "אמורים", "בתחילת", "עירוב", "אבל", "בשיורי", "עירוב", "אפילו", "כל", "שהוא"]

def words : List String := paragraph3 ++ paragraph4
abbrev needsFullMeasure (initialEruv remnant : Bool) := initialEruv && !remnant

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 25).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 6).take 9 = ["הני", "מילי", "בשיורי", "עירוב", "אבל", "בתחילת", "עירוב", "אימא", "לא"]) ∧
    (needsFullMeasure true false = true ∧ needsFullMeasure i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 25).take 13 = ["א\"ר", "יוסי", "במה", "דברים", "אמורים", "בתחילת", "עירוב", "אבל", "בשיורי", "עירוב", "אפילו", "כל", "שהוא"]) ∧
    (needsFullMeasure false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.InitialEruvNeedsTheMeasure
