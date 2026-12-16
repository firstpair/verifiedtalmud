import VerifiedTalmud.Catalog
/-! 33b:19–20. Kahana distinguishes a town enclosed before settlement from a town enclosed afterward. A wall can be present at the time of inquiry in both cases. With distinct dates, ruling out enclosure first forces the order in the second clause. The text does not specify a numbered Kahana. -/
namespace Talmud.TheWallAndSettlementInLeviticalTowns
open Catalog

def paragraph19 : List String := ["בשלמא", "הני", "תרתי", "לחיי", "אלא", "בתי", "ערי", "חומה", "ללוים", "מי", "אית", "להו", "והתניא", "ערים", "הללו", "אין", "עושין", "אותן", "לא", "כפרים", "קטנים", "ולא", "כרכים", "גדולים", "אלא", "עיירות", "בינוניות"]
def paragraph20 : List String := ["אמר", "רב", "כהנא", "לא", "קשיא", "כאן", "שהוקף", "ולבסוף", "ישב", "כאן", "שישב", "ולבסוף", "הוקף"]

def words : List String := paragraph19 ++ paragraph20
abbrev sequence125 (wall settled : Nat) := wall < settled

theorem textualCase (w s nowDay : Nat) :
    ((words.drop 5).take 7 = ["בתי", "ערי", "חומה", "ללוים", "מי", "אית", "להו"] ∧
     (words.drop 27).take 9 = ["אמר", "רב", "כהנא", "לא", "קשיא", "כאן", "שהוקף", "ולבסוף", "ישב"]) ∧
    (w < s → s < nowDay → sequence125 w s ∧ w < nowDay) := by
  refine ⟨by decide, ?_⟩
  unfold sequence125
  omega

theorem consequence (w s : Nat) :
    ((words.drop 36).take 4 = ["כאן", "שישב", "ולבסוף", "הוקף"]) ∧
    (w ≠ s → (¬ sequence125 w s ↔ s < w)) := by
  refine ⟨by decide, ?_⟩
  unfold sequence125
  omega

end Talmud.TheWallAndSettlementInLeviticalTowns
