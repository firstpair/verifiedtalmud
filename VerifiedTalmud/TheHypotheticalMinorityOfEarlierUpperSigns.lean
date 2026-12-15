import VerifiedTalmud.Catalog
/-! 48a:16–17. Model the hypothetical reading in the absence of the explicit impossibility clause. Assume the upper sign is present. A negative examination means that the lower sign was sought and absent. The concession is conjectural. -/
namespace Talmud.TheHypotheticalMinorityOfEarlierUpperSigns
open Catalog

def paragraph16 : List String := ["אי", "לא", "תנא", "אע\"פ", "שאי", "אפשר", "הוה", "אמינא", "רוב", "נשים", "תחתון", "אתי", "ברישא", "ומיעוט", "עליון", "אתי", "ברישא", "ורבי", "מאיר", "לטעמיה", "דחייש", "למיעוטא", "ורבנן", "לטעמייהו", "דלא", "חיישי", "למיעוטא"]
def paragraph17 : List String := ["והני", "מילי", "בסתמא", "אבל", "היכא", "דבדקן", "ולא", "אשכחן", "אימר", "מודו", "ליה", "רבנן", "לר\"מ", "דעליון", "קדים"]

def words : List String := paragraph16 ++ paragraph17
abbrev allowUpperFirst (meir negativeExam : Bool) := meir || negativeExam

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 17).take 2 = ["ורבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 10 = ["ורבי", "מאיר", "לטעמיה", "דחייש", "למיעוטא", "ורבנן", "לטעמייהו", "דלא", "חיישי", "למיעוטא"]) ∧
    (allowUpperFirst m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 12 = ["אבל", "היכא", "דבדקן", "ולא", "אשכחן", "אימר", "מודו", "ליה", "רבנן", "לר\"מ", "דעליון", "קדים"]) ∧
    (allowUpperFirst true e = allowUpperFirst false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheHypotheticalMinorityOfEarlierUpperSigns
