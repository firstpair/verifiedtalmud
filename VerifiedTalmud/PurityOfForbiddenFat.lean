import VerifiedTalmud.Catalog
/-! 70a:5. Two cases in Abaye’s rejected analogy. The tereifa is of a kosher species, the other animal is of a nonkosher species. -/
namespace Talmud.PurityOfForbiddenFat
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "טריפה", "לגופיה", "איצטריך", "שלא", "תאמר", "הואיל", "וטמאה", "אסורה", "מחיים", "וטריפה", "אסורה", "מחיים", "מה", "טמאה", "חלבה", "טמא", "אף", "טריפה", "חלבה", "טמא"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 2 = ["אמר", "אביי"]) else
  false
def forbiddenAlive (_tereifa : Bool) := true
def fatImpure (tereifa : Bool) := !tereifa

theorem comparison (a b : Bool) :
    named «abaye» = true ∧
    (words.drop 9).take 6 = ["וטמאה", "אסורה", "מחיים", "וטריפה", "אסורה", "מחיים"] ∧
    (forbiddenAlive a = forbiddenAlive b ∧ (fatImpure a = fatImpure b ↔ a = b)) := by
  cases a <;> cases b <;> decide

theorem refute :
    named «abaye» = true ∧
    (words.drop 6).take 2 = ["שלא", "תאמר"] ∧
    (words.drop 15).take 8 = ["מה", "טמאה", "חלבה", "טמא", "אף", "טריפה", "חלבה", "טמא"] ∧
    (¬ (∀ b : Bool, forbiddenAlive b = true → fatImpure b = true)) := by
  decide

end Talmud.PurityOfForbiddenFat
