import VerifiedTalmud.Catalog
/-! 44b:1. The first flag marks fleeing, the second falling slain. The verses join them: those who fled were slain, so flight is the beginning of falling. Two verses are cited, I Samuel 4:17 and I Samuel 31:1; the proof is modeled as needing at least two. -/
namespace Talmud.FleeingIsTheBeginningOfFalling
open Catalog

def words : List String := ["שתחילת", "ניסה", "נפילה", "שנאמר", "(שמואל", "א", "ד,", "יז)", "נס", "ישראל", "לפני", "פלשתים", "וגם", "מגפה", "גדולה", "היתה", "בעם", "ולהלן", "הוא", "אומר", "(שמואל", "א", "לא,", "א)", "וינוסו", "[אנשי]", "ישראל", "מפני", "פלשתים", "ויפלו", "חללים", "וגו'"]

abbrev falls (fled slain : Bool) : Bool := fled && slain
abbrev proven (verses : Nat) : Bool := decide (2 ≤ verses)

theorem textualCase (f s : Bool) :
    ((words.drop 0).take 3 = ["שתחילת", "ניסה", "נפילה"]) ∧
    (falls f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence  :
    ((words.drop 27).take 4 = ["מפני", "פלשתים", "ויפלו", "חללים"]) ∧
    (proven 2 = true ∧ proven 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FleeingIsTheBeginningOfFalling
