import VerifiedTalmud.Catalog
/-! 76b:16. Assume writing and delivery both satisfy the twelve-month condition. True means established validity. Use absence of a definite Boolean outcome for unknown order. This describes evidence and makes no assumption of simultaneity. -/
namespace Talmud.OrderOfDeliveryAndDeathAfterTwelveMonths
open Catalog

def words : List String := ["כתבו", "לאחר", "י\"ב", "חדש", "ונתנו", "לאחר", "י\"ב", "חדש", "ומת", "אם", "הגט", "קודם", "למיתה", "ה\"ז", "גט", "ואם", "מיתה", "קדמה", "לגט", "אינו", "גט", "ואם", "אין", "ידוע", "זו", "היא", "שאמרו", "מגורשת", "ואינה", "מגורשת:"]

inductive Evidence where | deliveryFirst | deathFirst | unknown deriving DecidableEq
abbrev status (e : Evidence) : Option Bool := match e with | .deliveryFirst => some true | .deathFirst => some false | .unknown => none

theorem textualCase (e : Evidence) :
    ((words.drop 0).take 8 = ["כתבו", "לאחר", "י\"ב", "חדש", "ונתנו", "לאחר", "י\"ב", "חדש"] ∧
     (words.drop 9).take 12 = ["אם", "הגט", "קודם", "למיתה", "ה\"ז", "גט", "ואם", "מיתה", "קדמה", "לגט", "אינו", "גט"]) ∧
    (status e = some true ↔ e = .deliveryFirst) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Evidence) :
    ((words.drop 21).take 9 = ["ואם", "אין", "ידוע", "זו", "היא", "שאמרו", "מגורשת", "ואינה", "מגורשת:"]) ∧
    ((status e ≠ some true ∧ status e ≠ some false) ↔ e = .unknown) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OrderOfDeliveryAndDeathAfterTwelveMonths
