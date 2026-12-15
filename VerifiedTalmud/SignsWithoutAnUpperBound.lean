import VerifiedTalmud.Catalog
/-! 16a:17–18. He lists only events with a fixed time; the father’s death has neither bound. They have no upper bound but do have a lower one, so they count as fixed. The first flag marks a lower bound, the second an upper bound. -/
namespace Talmud.SignsWithoutAnUpperBound
open Catalog

def paragraph17 : List String := ["ואלא", "ניתני", "תנא", "דבר", "שיש", "לו", "קצבה", "קתני", "דבר", "שאין", "לו", "קצבה", "לא", "קתני"]
def paragraph18 : List String := ["והא", "סימנין", "דאין", "להם", "קצבה", "וקתני", "אמר", "רב", "ספרא", "אין", "להם", "קצבה", "למעלה", "אבל", "יש", "להם", "קצבה"]

def words : List String := paragraph17 ++ paragraph18
abbrev listed (lowerBound upperBound : Bool) : Bool := lowerBound || upperBound

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 21).take 2 = ["רב", "ספרא"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     (words.drop 3).take 11 = ["דבר", "שיש", "לו", "קצבה", "קתני", "דבר", "שאין", "לו", "קצבה", "לא", "קתני"]) ∧
    (listed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 23).take 8 = ["אין", "להם", "קצבה", "למעלה", "אבל", "יש", "להם", "קצבה"]) ∧
    (listed true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.SignsWithoutAnUpperBound
