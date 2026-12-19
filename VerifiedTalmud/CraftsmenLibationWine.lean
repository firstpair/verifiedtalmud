import VerifiedTalmud.Catalog
/-! 71a:2. May ask price. The flag says whether entered; forbidden. -/
namespace Talmud.CraftsmenLibationWine
open Catalog

def words : List String := ["מתני׳", "האומנין", "של", "ישראל", "ששלח", "להם", "עובד", "כוכבים", "חבית", "של", "יין", "נסך", "בשכרן", "מותר", "לומר", "תן", "לנו", "את", "דמיה", "משנכנסה", "לרשותן", "אסור:"]

abbrev mayAskMoney5332 (entered : Bool) : Bool := !entered

theorem textualCase  :
    ((words.drop 13).take 6 = ["מותר", "לומר", "תן", "לנו", "את", "דמיה"]) ∧
    (mayAskMoney5332 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["משנכנסה", "לרשותן", "אסור:"]) ∧
    (mayAskMoney5332 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CraftsmenLibationWine
