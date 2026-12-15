import VerifiedTalmud.Catalog
/-! 34b:5–7. The first flag marks the means he used, the second that he intended to gain by it. Rava answers both for Rabbi Eliezer and for the Rabbis that in each case the Sages penalized him through what he did; given the act, the penalty follows his intent. The flags are as before. He intended to purify himself by cutting it, so with that very cutting the Sages penalized him; where he did not act that way, no penalty attaches to it. -/
namespace Talmud.PenalizedThroughWhatHeDid
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "דר'", "אליעזר", "אדרבי", "אליעזר", "קשיא", "דרבנן", "אדרבנן", "לא", "קשיא"]
def paragraph6 : List String := ["אלא", "דר'", "אליעזר", "אדרבי", "אליעזר", "לא", "קשיא", "כדשנינן", "רבנן", "אדרבנן", "נמי", "לא", "קשיא", "הכא", "במאי", "דעבד", "קנסוה", "הכא", "במאי", "דעבד", "קנסוה"]
def paragraph7 : List String := ["במאי", "איכוין", "למישרייה", "בהאי", "מומא", "בהאי", "מומא", "קנסוה", "רבנן", "דבהאי", "מומא", "לא", "לישתרי", "ליה", "והכא", "במאי", "דעבד", "קנסוה", "איכוין", "לטהורי", "נפשיה", "בהאי", "קציצה", "בהאי", "קציצה", "קנסוה", "רבנן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev forbiddenThrough (actedThis intendedThis : Bool) : Bool := actedThis && intendedThis

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 2 = ["אדרבי", "אליעזר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 4 = ["הכא", "במאי", "דעבד", "קנסוה"]) ∧
    (forbiddenThrough true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 55).take 4 = ["בהאי", "קציצה", "קנסוה", "רבנן"]) ∧
    (forbiddenThrough true true = true ∧ forbiddenThrough false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PenalizedThroughWhatHeDid
