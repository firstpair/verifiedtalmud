import VerifiedTalmud.Catalog
/-! 9a:9. Lamb or goat. A female goat. -/
namespace Talmud.IdolatryOfferingsDiffer
open Catalog

def words : List String := ["מתני׳", "כל", "המצות", "שבתורה", "שחייבין", "על", "זדונן", "כרת", "ועל", "שגגתן", "חטאת", "היחיד", "מביא", "כשבה", "ושעירה", "והנשיא", "שעיר", "ומשיח", "וב\"ד", "מביאין", "פר", "ובעבודת", "כוכבים", "היחיד", "והנשיא", "והמשיח", "מביאין", "שעירה", "וב\"ד", "פר", "ושעיר", "פר", "לעולה", "ושעיר", "לחטאת"]

abbrev individualFemaleGoat4389 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 4 = ["היחיד", "מביא", "כשבה", "ושעירה"]) ∧
    (individualFemaleGoat4389 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["ובעבודת", "כוכבים", "היחיד", "והנשיא", "והמשיח", "מביאין", "שעירה"]) ∧
    (individualFemaleGoat4389 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatryOfferingsDiffer
