import VerifiedTalmud.Catalog
/-! 45b:20–21. The first flag marks an inference from a superfluous clause, the second that the opening clause would then also yield one. Rava thought the inference came from a superfluous clause, which would raise the difficulty; it did not. The first flag marks the age after the time, the second two pubic hairs. After the time without two hairs one is still a minor, so “after the time” must mean with two hairs. Rav Hamnuna, who made the inference, is left unnamed because the catalog has two people of that name. -/
namespace Talmud.RavaErredOnTheInference
open Catalog

def paragraph20 : List String := ["ולא", "היא", "רבא", "קטעי", "הוא", "סבר", "רב", "המנונא", "ממשנה", "יתירה", "קדייק", "ואדדייק", "מסיפא", "לידוק", "מרישא"]
def paragraph21 : List String := ["ולא", "היא", "רב", "המנונא", "מגופא", "דמתניתין", "קא", "דייק", "הא", "לאחר", "זמן", "היכי", "דמי", "אי", "דלא", "אייתי", "שתי", "שערות", "קטן", "הוא", "אלא", "לאו", "דאייתי", "שתי", "שערות"]

def words : List String := paragraph20 ++ paragraph21
abbrev isAdult (afterTime twoHairs : Bool) := afterTime && twoHairs
abbrev raisesDifficulty (fromSuperfluous alsoFromStart : Bool) := fromSuperfluous && alsoFromStart

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 2 = ["רבא", "קטעי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 11).take 4 = ["ואדדייק", "מסיפא", "לידוק", "מרישא"]) ∧
    (raisesDifficulty true true = true ∧ raisesDifficulty false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 7 = ["אי", "דלא", "אייתי", "שתי", "שערות", "קטן", "הוא"]) ∧
    (isAdult true false = false ∧ isAdult true true = true ∧ isAdult false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RavaErredOnTheInference
