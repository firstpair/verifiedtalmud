import VerifiedTalmud.Catalog
/-! 58b:25. Reish Lakish: a gentile who kept a day of rest is liable to death, since “day and night shall not cease”; flag: he rested; the number is the day of the week. Ravina (left unnamed, the catalog does not settle which Ravina) adds: even a Monday of rest makes him liable. -/
namespace Talmud.GentileWhoRestsOnAnyDay
open Catalog

def words : List String := ["ואר\"ל", "עובד", "כוכבים", "ששבת", "חייב", "מיתה", "שנא'", "(בראשית", "ח,", "כב)", "ויום", "ולילה", "לא", "ישבותו", "ואמר", "מר", "אזהרה", "שלהן", "זו", "היא", "מיתתן", "אמר", "רבינא", "אפי'", "שני", "בשבת"]

abbrev liable (restedDay : Bool) (dayOfWeek : Nat) : Bool := restedDay && decide (dayOfWeek ≤ 7)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 1 = ["ואר\"ל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 5 = ["עובד", "כוכבים", "ששבת", "חייב", "מיתה"]) ∧
    (liable a 7 = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 2 = ["שני", "בשבת"]) ∧
    (liable true 2 = true ∧ liable false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileWhoRestsOnAnyDay
