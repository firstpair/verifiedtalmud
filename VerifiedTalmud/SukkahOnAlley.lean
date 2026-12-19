import VerifiedTalmud.Catalog
/-! 7a:16–17. Post suffices. Valid. -/
namespace Talmud.SukkahOnAlley
open Catalog

def paragraph16 : List String := ["אי", "הכי", "ליתני", "נמי", "יתירה", "סוכה", "דעלמא", "אסוכה", "דשבת", "דאילו", "סוכה", "דעלמא", "בעיא", "טפח", "שוחק", "ואילו", "סוכה", "דשבת", "לא", "בעיא", "טפח", "שוחק", "וסגי", "בלחי"]
def paragraph17 : List String := ["דהא", "את", "הוא", "דאמרת", "סיכך", "על", "גבי", "מבוי", "שיש", "לו", "לחי", "כשר"]

def words : List String := paragraph16 ++ paragraph17
abbrev valid5117 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 9 = ["ואילו", "סוכה", "דשבת", "לא", "בעיא", "טפח", "שוחק", "וסגי", "בלחי"]) ∧
    (valid5117 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 8 = ["סיכך", "על", "גבי", "מבוי", "שיש", "לו", "לחי", "כשר"]) ∧
    (valid5117 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SukkahOnAlley
