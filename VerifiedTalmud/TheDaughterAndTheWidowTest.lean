import VerifiedTalmud.Catalog
/-! 75a:1. The first clause transfers eligibility to the widow under this particular test of priestly marriage. Together the two clauses give agreement of the two classifications for the man under consideration. -/
namespace Talmud.TheDaughterAndTheWidowTest
open Catalog

def words : List String := ["כל", "שאתה", "נושא", "בתו", "אתה", "נושא", "אלמנתו", "וכל", "שאי", "אתה", "נושא", "בתו", "אי", "אתה", "נושא", "אלמנתו"]

abbrev clauses679 (daughter widow : Bool) := (daughter = true → widow = true) ∧ (daughter = false → widow = false)

theorem textualCase (w : Bool) :
    ((words.drop 0).take 7 = ["כל", "שאתה", "נושא", "בתו", "אתה", "נושא", "אלמנתו"]) ∧
    (clauses679 true w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d w : Bool) :
    ((words.drop 7).take 9 = ["וכל", "שאי", "אתה", "נושא", "בתו", "אי", "אתה", "נושא", "אלמנתו"]) ∧
    (clauses679 d w ↔ d = w) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

end Talmud.TheDaughterAndTheWidowTest
