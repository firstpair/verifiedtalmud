import VerifiedTalmud.Catalog
/-! 99b:2–3. The flag says whether a side path was given by agreement. At any time. -/
namespace Talmud.InnerGardenPath
open Catalog

def paragraph2 : List String := ["מתני׳", "מי", "שיש", "לו", "גינה", "לפנים", "מגינתו", "של", "חברו", "נכנס", "בשעה", "שדרך", "בני", "אדם", "נכנסים", "ויוצא", "בשעה", "שדרך", "בני", "אדם", "יוצאין", "ואינו", "מכניס", "לתוכה", "תגרין", "ולא", "יכנס", "מתוכה", "לתוך", "שדה", "אחרת", "והחיצון", "זורע", "את", "הדרך"]
def paragraph3 : List String := ["נתנו", "לו", "דרך", "מן", "הצד", "מדעת", "שניהן", "נכנס", "בשעה", "שהוא", "רוצה", "ויוצא", "בשעה", "שרוצה", "ומכניס", "לתוכה", "תגרין", "ולא", "יכנס", "מתוכה", "לתוך", "שדה", "אחרת", "זה", "וזה", "אינן", "רשאים", "לזורעה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev anyTime2300 (sidePath : Bool) := sidePath

theorem textualCase  :
    ((words.drop 9).take 6 = ["נכנס", "בשעה", "שדרך", "בני", "אדם", "נכנסים"]) ∧
    (anyTime2300 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 42).take 4 = ["נכנס", "בשעה", "שהוא", "רוצה"]) ∧
    (anyTime2300 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InnerGardenPath
