import VerifiedTalmud.Catalog
/-! 19a:22–23. Units count chapters or verses that can be finished before reaching the row of mourners; even one suffices if it can be finished. The mishna also means that even one chapter or one verse finished before the row suffices; the first flag marks the whole Shema, the number the units finished. -/
namespace Talmud.ShemaAfterTheBurialBeforeTheRow
open Catalog

def paragraph22 : List String := ["קברו", "את", "המת", "וחזרו", "וכו':", "אם", "יכולים", "להתחיל", "ולגמור", "את", "כולה", "אין", "אבל", "פרק", "אחד", "או", "פסוק", "אחד", "לא", "ורמינהו", "קברו", "את", "המת", "וחזרו", "אם", "יכולין", "להתחיל", "ולגמור", "אפילו", "פרק", "אחד", "או", "פסוק", "אחד"]
def paragraph23 : List String := ["הכי", "נמי", "קאמר", "אם", "יכולין", "להתחיל", "ולגמור", "אפי'", "פרק", "אחד", "או", "אפילו", "פסוק", "אחד", "עד", "שלא", "יגיעו", "לשורה", "יתחילו", "ואם", "לאו", "לא", "יתחילו"]

def words : List String := paragraph22 ++ paragraph23
abbrev begin (finishesBeforeRow : Bool) (unit : Nat) : Bool := finishesBeforeRow && decide (1 ≤ unit)
abbrev mishnaRead (whole : Bool) (unit : Nat) : Bool := whole || decide (1 ≤ unit)

theorem textualCase  :
    ((words.drop 19).take 5 = ["ורמינהו", "קברו", "את", "המת", "וחזרו"]) ∧
    (begin true 1 = true ∧ begin false 3 = false ∧ begin true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 3 = ["הכי", "נמי", "קאמר"]) ∧
    (mishnaRead false 1 = true ∧ mishnaRead false 0 = false ∧ mishnaRead true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShemaAfterTheBurialBeforeTheRow
