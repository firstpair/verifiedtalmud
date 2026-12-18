import VerifiedTalmud.Catalog
/-! Tamid 27a:18 proposes beside the head instead of underneath it. For this particular argument assume the ordinary sash contains the mixture exactly when it shares the mixed high-priestly design. Keep the proposed position and the composition of the high priest’s sash fixed. The question precedes further answers about bedding and the stiffness of the garments. -/
namespace Talmud.PositionOfThePriestlySash
open Catalog

def earlier : List String := ["ה\"נ", "מסתברא", "דכנגד", "ראשיהן", "דאי", "אמרת", "תחת", "ראשיהן", "נהי", "דניתנו", "ליהנות", "בהן", "תיפוק", "ליה", "משום", "איסורא", "דכלאים"]
def later : List String := ["הניחא", "למ\"ד", "אבנטו", "של", "כ\"ג", "לא", "זהו", "אבנטו", "של", "כהן", "הדיוט", "אלא", "למ\"ד", "אבנטו", "של", "כהן", "הדיוט", "זהו", "אבנטו", "של", "כ\"ג", "מאי", "איכא", "למימר"]

abbrev difficulty1897 (under same mixed : Bool) := under && same && mixed

theorem textualCase (s m : Bool) :
    (earlier.drop 12 = ["תיפוק","ליה","משום","איסורא","דכלאים"] ∧ (later.drop 5).take 2 = ["לא","זהו"]) ∧
    (difficulty1897 true s m ≠ difficulty1897 false s m ↔ s = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

theorem consequence (u m : Bool) :
    ((earlier.drop 6).take 2 = ["תחת","ראשיהן"] ∧ later.drop 17 = ["זהו","אבנטו","של","כ\"ג","מאי","איכא","למימר"]) ∧
    (difficulty1897 u true m ≠ difficulty1897 u false m ↔ u = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

end Talmud.PositionOfThePriestlySash
