import VerifiedTalmud.Catalog
/-! 15b:6. The two alternatives considered in the question about offspring born after redemption. Each flag records one of the two reasons supplied here. -/
namespace Talmud.DeferredOffspringChoices
open Catalog

def words : List String := ["דלאחר", "פדיונן", "מה", "תהא", "עליהן", "אמר", "רב", "הונא", "כונסן", "לכיפה", "והן", "מתין", "דהיכי", "ליעביד", "ליקרבינהו", "מכח", "קדושה", "דחויה", "קאתו", "ליפרקינהו", "לא", "אלימי", "למיתפס", "פדיונן"]

def named (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 5).take 3 = ["אמר", "רב", "הונא"]) else
  false
def available (deferred transferable : Bool) := !deferred || transferable

theorem neither (d t : Bool) :
    named «rav-huna» = true ∧
    (words.drop 14).take 5 = ["ליקרבינהו", "מכח", "קדושה", "דחויה", "קאתו"] ∧
    (words.drop 19).take 5 = ["ליפרקינהו", "לא", "אלימי", "למיתפס", "פדיונן"] ∧
    (available d t = false ↔ d = true ∧ t = false) := by
  cases d <;> cases t <;> decide

theorem independent (d t : Bool) :
    named «rav-huna» = true ∧
    (words.drop 12).take 2 = ["דהיכי", "ליעביד"] ∧
    (available d true = true ∧ available false t = true) := by
  cases d <;> cases t <;> decide

end Talmud.DeferredOffspringChoices
