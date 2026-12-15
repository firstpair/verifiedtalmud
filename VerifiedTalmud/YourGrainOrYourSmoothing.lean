import VerifiedTalmud.Catalog
/-! 47a:10. One Sage reads “your grain”: grain grown by a gentile is exempt; flags: grown by a Jew, smoothed by a Jew. The other reads “your smoothing”: the obligation follows who smoothed the pile. -/
namespace Talmud.YourGrainOrYourSmoothing
open Catalog

def words : List String := ["במאי", "קמיפלגי", "מ\"ס", "דגנך", "ולא", "דגן", "עובד", "כוכבים", "ומר", "סבר", "דיגונך", "ולא", "דיגון", "עובד", "כוכבים"]

abbrev mustTithe (grownByJew smoothedByJew smoothingRule : Bool) : Bool := if smoothingRule then smoothedByJew else grownByJew

theorem textualCase (a b : Bool) :
    ((words.drop 3).take 5 = ["דגנך", "ולא", "דגן", "עובד", "כוכבים"]) ∧
    (mustTithe a b false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 8).take 7 = ["ומר", "סבר", "דיגונך", "ולא", "דיגון", "עובד", "כוכבים"]) ∧
    (mustTithe a b true = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.YourGrainOrYourSmoothing
