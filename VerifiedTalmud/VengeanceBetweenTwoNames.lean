import VerifiedTalmud.Catalog
/-! 33a:22. “God of vengeance, Lord” places vengeance between two names of God. Rav Aḥa Karḥina’a, who raises the objection, has no catalog entry. Then vengeance too would be great; the objection holds when it is placed between them but not counted great. The flags mark greatness and placement. -/
namespace Talmud.VengeanceBetweenTwoNames
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אחא", "קרחינאה", "אלא", "מעתה", "גדולה", "נקמה", "שנתנה", "בין", "שתי", "אותיות", "שנאמר", "(תהלים", "צד,", "א)", "אל", "נקמות", "ה'"]

abbrev placedBetween (names : Nat) : Bool := decide (names = 2)
abbrev objectionHolds (vengeanceGreat : Bool) (between : Bool) : Bool := between && !vengeanceGreat

theorem textualCase  :
    ((words.drop 17).take 3 = ["אל", "נקמות", "ה'"]) ∧
    (placedBetween 2 = true ∧ placedBetween 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Bool) :
    ((words.drop 5).take 4 = ["אלא", "מעתה", "גדולה", "נקמה"]) ∧
    (objectionHolds false true = true ∧ objectionHolds g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.VengeanceBetweenTwoNames
