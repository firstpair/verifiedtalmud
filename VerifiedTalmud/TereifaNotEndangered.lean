import VerifiedTalmud.Catalog
/-! 37b:1. The flag says whether they are the same. It would be derived a fortiori. -/
namespace Talmud.TereifaNotEndangered
open Catalog

def words : List String := ["ואי", "סלקא", "דעתך", "טרפה", "היינו", "מסוכנת", "לכתוב", "רחמנא", "חלב", "נבלה", "יעשה", "לכל", "מלאכה", "וחלב", "טרפה", "לא", "תאכלוהו", "ואנא", "אמינא", "ומה", "מחיים", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "חלב", "לאחר", "מיתה", "מיבעיא"]

abbrev needed2995 (same : Bool) : Bool := !same

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואי", "סלקא", "דעתך", "טרפה", "היינו", "מסוכנת"]) ∧
    (needed2995 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["ומה", "מחיים", "אתי", "איסור", "טרפה", "חייל", "אאיסור", "חלב"]) ∧
    (needed2995 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TereifaNotEndangered
