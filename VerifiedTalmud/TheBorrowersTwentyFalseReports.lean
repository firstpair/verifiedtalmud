import VerifiedTalmud.Catalog
/-! 49b:1. Each of the five actual outcomes admits four different reports. Count ordered pairs so that reversing a substitution is counted separately. All five outcomes require payment by this borrower. Every mismatched report preserves payment, explaining exemption from the offering despite falsehood. -/
namespace Talmud.TheBorrowersTwentyFalseReports
open Catalog

def words : List String := ["מת", "והוא", "שנשבר", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבר", "והוא", "שמת", "או", "נשבה", "או", "נגנב", "או", "אבד", "נשבה", "והוא", "שמת", "או", "נשבר", "או", "נגנב", "או", "אבד", "נגנב", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "אבד", "אבד", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב", "משביעך", "אני", "ואמר", "אמן", "פטור"]

abbrev events276 := ["מת","נשבר","נשבה","נגנב","אבד"]
abbrev reports276 := events276.flatMap (fun actual => (events276.filter (fun report => report != actual)).map (fun report => (actual,report)))
abbrev payment276 (event : String) := events276.contains event

theorem textualCase  :
    ((words.drop 0).take 9 = ["מת", "והוא", "שנשבר", "או", "נשבה", "או", "נגנב", "או", "אבד"] ∧
     (words.drop 36).take 9 = ["אבד", "והוא", "שמת", "או", "נשבר", "או", "נשבה", "או", "נגנב"]) ∧
    (reports276.length = 20 ∧ reports276.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 5 = ["משביעך", "אני", "ואמר", "אמן", "פטור"]) ∧
    (reports276.all (fun p => p.1 != p.2 && payment276 p.1 && payment276 p.2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBorrowersTwentyFalseReports
