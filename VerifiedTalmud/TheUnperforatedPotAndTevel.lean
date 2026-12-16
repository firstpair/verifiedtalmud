import VerifiedTalmud.Catalog
/-! 128a:1. Compare a test limited to Torah-level tevel with one also recognizing rabbinically untithed produce. The question concerns movement on Shabbat. In the case supplied, the produce lacks Torah-level status but is untithed by rabbinic law. It refutes the inference from lack of Torah-level tevel to absence of this restriction. -/
namespace Talmud.TheUnperforatedPotAndTevel
open Catalog

def words : List String := ["אבל", "לא", "את", "הטבל", "וכו':", "פשיטא", "לא", "צריכא", "בטבל", "טבול", "מדרבנן", "שזרעו", "בעציץ", "שאינו", "נקוב:"]

abbrev blocked879 (torah rabbinic : Bool) := torah || rabbinic

theorem textualCase (t r : Bool) :
    ((words.drop 0).take 4 = ["אבל", "לא", "את", "הטבל"] ∧
     (words.drop 8).take 3 = ["בטבל", "טבול", "מדרבנן"]) ∧
    (blocked879 t r ≠ t ↔ t = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence  :
    ((words.drop 11).take 4 = ["שזרעו", "בעציץ", "שאינו", "נקוב:"]) ∧
    (blocked879 false true = true ∧ ¬ (∀ r, blocked879 false r = false)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => Bool.noConfusion (h true)⟩

end Talmud.TheUnperforatedPotAndTevel
