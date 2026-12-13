import VerifiedTalmud.Catalog
/-! 17b:14. Rava discusses succession to a gentile father. The switch records whether rabbinic law is included in the comparison. -/
namespace Talmud.InheritanceSources
open Catalog

def words : List String := ["אמר", "רבא", "דבר", "תורה", "עובד", "כוכבים", "יורש", "את", "אביו", "שנאמר", "וחשב", "עם", "קונהו", "ולא", "עם", "יורשי", "קונהו", "מכלל", "דאית", "ליה", "יורשים", "גר", "את", "העובד", "כוכבים", "אינו", "מדברי", "תורה", "אלא", "מדברי", "סופרים"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false
def inherits (converted rabbinic : Bool) := !converted || rabbinic

theorem change (c : Bool) :
    named «rava» = true ∧
    (words.drop 2).take 7 = ["דבר", "תורה", "עובד", "כוכבים", "יורש", "את", "אביו"] ∧
    (words.drop 21).take 10 = ["גר", "את", "העובד", "כוכבים", "אינו", "מדברי", "תורה", "אלא", "מדברי", "סופרים"] ∧
    (inherits c false ≠ inherits c true ↔ c = true) := by
  cases c <;> decide

theorem result (c : Bool) :
    named «rava» = true ∧
    (words.drop 17).take 4 = ["מכלל", "דאית", "ליה", "יורשים"] ∧
    (words.drop 29).take 2 = ["מדברי", "סופרים"] ∧
    (inherits c true = true) := by
  cases c <;> decide

end Talmud.InheritanceSources
