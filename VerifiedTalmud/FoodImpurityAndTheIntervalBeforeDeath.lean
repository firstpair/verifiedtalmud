import VerifiedTalmud.Catalog
/-! 121b:10–11. Use the stated case as a counterexample and record food and carcass impurity in order. Fix the separation of either flesh or limb in the described interval and vary only the later status. -/
namespace Talmud.FoodImpurityAndTheIntervalBeforeDeath
open Catalog

def paragraph10 : List String := ["ועובד", "כוכבים", "ששחט", "בהמה", "טהורה", "לישראל", "ומפרכסת", "מטמאה", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלה"]
def paragraph11 : List String := ["אבר", "הפורש", "ממנה", "כפורש", "מן", "החי", "ובשר", "הפורש", "ממנה", "כפורש", "מן", "החי", "ואסור", "לבני", "נח", "ואפילו", "לאחר", "שתצא", "נפשה"]

def words : List String := paragraph10 ++ paragraph11
abbrev impurityDuring := (true, false)
abbrev prohibited (separatedAlive _nowDead : Bool) := separatedAlive

theorem textualCase  :
    ((words.drop 6).take 8 = ["ומפרכסת", "מטמאה", "טומאת", "אוכלין", "אבל", "לא", "טומאת", "נבלה"]) ∧
    (¬ (impurityDuring.1 = true → impurityDuring.2 = true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 14).take 12 = ["אבר", "הפורש", "ממנה", "כפורש", "מן", "החי", "ובשר", "הפורש", "ממנה", "כפורש", "מן", "החי"] ∧
     (words.drop 29).take 4 = ["ואפילו", "לאחר", "שתצא", "נפשה"]) ∧
    (prohibited true d = true ∧ prohibited true d = prohibited true (!d)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FoodImpurityAndTheIntervalBeforeDeath
