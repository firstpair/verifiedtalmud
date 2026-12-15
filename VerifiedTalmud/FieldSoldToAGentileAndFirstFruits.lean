import VerifiedTalmud.Catalog
/-! 47a:7. The flag says he sold his field to a gentile; he must buy first fruits from it and bring them. The penalty is for the betterment of the world, so that fields are not sold to gentiles; it applies once the field was sold. -/
namespace Talmud.FieldSoldToAGentileAndFirstFruits
open Catalog

def words : List String := ["מתני׳", "המוכר", "את", "שדהו", "לעובד", "כוכבים", "לוקח", "ומביא", "ממנו", "בכורים", "מפני", "תיקון", "העולם:"]

abbrev mustBuyFirstFruits (soldToGentile : Bool) : Bool := soldToGentile

theorem textualCase (a : Bool) :
    ((words.drop 1).take 9 = ["המוכר", "את", "שדהו", "לעובד", "כוכבים", "לוקח", "ומביא", "ממנו", "בכורים"]) ∧
    (mustBuyFirstFruits a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 8).take 4 = ["ממנו", "בכורים", "מפני", "תיקון"]) ∧
    (mustBuyFirstFruits true = true ∧ mustBuyFirstFruits false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FieldSoldToAGentileAndFirstFruits
