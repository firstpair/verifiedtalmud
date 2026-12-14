import VerifiedTalmud.Catalog
/-! 5b:22–24. On Rava’s view a transgressive act takes effect only where a verse shows it; the second flag marks such a verse. “For a vow it shall not be accepted”: it does not effect acceptance, but it is consecrated; with the verse the act takes effect. Abaye reads the verse as teaching that it is not like a valid mitzva. -/
namespace Talmud.BlemishedConsecrationUnderRava
open Catalog

def paragraph22 : List String := ["והרי", "הקדיש", "בעלי", "מומין", "למזבח", "דרחמנא", "אמר", "(ויקרא", "כב,", "כ)", "כל", "אשר", "בו", "מום", "לא", "תקריבו", "ותנן", "המקדיש", "בעלי", "מומין", "לגבי", "מזבח", "אף", "על", "פי", "שהוא", "בלא", "תעשה", "מה", "שעשה", "עשוי", "תיובתא", "דרבא"]
def paragraph23 : List String := ["אמר", "לך", "רבא", "שאני", "התם", "דאמר", "קרא", "(ויקרא", "כב,", "כג)", "ולנדר", "לא", "ירצה", "רצוי", "הוא", "דלא", "מרצה", "הא", "מיקדש", "קדשי"]
def paragraph24 : List String := ["ולאביי", "אי", "דלא", "אמר", "רחמנא", "ולנדר", "לא", "ירצה", "הוה", "אמינא", "כעובר", "מצוה", "וכשר", "קמשמע", "לן"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev ravaEffective (transgressive verseShowsTakes : Bool) := !transgressive || verseShowsTakes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 33).take 4 = ["אמר", "לך", "רבא", "שאני"]) else
  if p = «abaye» then decide ((words.drop 53).take 2 = ["ולאביי", "אי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 5 = ["מה", "שעשה", "עשוי", "תיובתא", "דרבא"]) ∧
    (ravaEffective true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 7 = ["רצוי", "הוא", "דלא", "מרצה", "הא", "מיקדש", "קדשי"]) ∧
    (ravaEffective t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BlemishedConsecrationUnderRava
