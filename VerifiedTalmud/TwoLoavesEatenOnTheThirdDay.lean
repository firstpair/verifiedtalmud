import VerifiedTalmud.Catalog
/-! 100b:3. They are baked on Friday because baking does not override Shabbat, and are eaten on the festival, the third day. Baked on the festival eve and eaten on the festival, the second day, within the limit of two to three. -/
namespace Talmud.TwoLoavesEatenOnTheThirdDay
open Catalog

def words : List String := ["מתני׳", "שתי", "הלחם", "נאכלות", "אין", "פחות", "משנים", "ולא", "יותר", "על", "שלשה", "כיצד", "נאפות", "מערב", "יום", "טוב", "נאכלות", "ביום", "טוב", "לשנים", "חל", "יום", "טוב", "להיות", "אחר", "השבת", "נאכלות", "לשלשה"]

abbrev daysToEat (festivalAfterShabbat : Bool) : Nat := if festivalAfterShabbat then 3 else 2
abbrev withinLimit (d : Nat) : Bool := 2 ≤ d && d ≤ 3

theorem textualCase  :
    ((words.drop 4).take 7 = ["אין", "פחות", "משנים", "ולא", "יותר", "על", "שלשה"]) ∧
    (daysToEat true = 3 ∧ withinLimit (daysToEat true) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["נאפות", "מערב", "יום", "טוב", "נאכלות", "ביום", "טוב", "לשנים"]) ∧
    (daysToEat false = 2 ∧ withinLimit (daysToEat false) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLoavesEatenOnTheThirdDay
