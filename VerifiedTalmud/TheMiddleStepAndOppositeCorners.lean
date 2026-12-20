import VerifiedTalmud.Catalog
/-! 30b:11, 30b:15. Number the three steps by one, two and three. The second is uniquely between the extremes and equidistant from them. Each corner application reaches both adjacent faces. Northeast and southwest cover each face once before the remainder is poured at the southern base. -/
namespace Talmud.TheMiddleStepAndOppositeCorners
open Catalog

def paragraph11 : List String := ["ואבן", "היתה", "לפני", "המנורה", "ובה", "ג'", "מעלות", "שעליה", "כהן", "עומד", "ומטיב", "את", "הנרות", "ומניח", "את", "הכוז", "על", "מעלה", "שניה", "ויצא:"]
def paragraph15 : List String := ["שחט", "השוחט", "וקבל", "המקבל", "בא", "לו", "לקרן", "מזרחית", "צפונית", "ונותן", "מזרחה", "צפונה", "מערבית", "דרומית", "ונותן", "מערבה", "דרומה", "שירי", "הדם", "היה", "שופך", "אל", "יסוד", "דרומית"]
def words : List String := paragraph11 ++ paragraph15

inductive Side where
  | east | north | west | south
  deriving DecidableEq
def firstCorner : Side → Bool
  | .east | .north => true
  | _ => false
def secondCorner : Side → Bool
  | .west | .south => true
  | _ => false

theorem betweenSteps (s : Nat) :
    ((words.drop 13).take 6 = ["ומניח", "את", "הכוז", "על", "מעלה", "שניה"]) ∧
    (1 ≤ s → s ≤ 3 → (s - 1 = 3 - s ↔ s = 2)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoApplications (s : Side) :
    ((words.drop 29).take 8 = ["ונותן", "מזרחה", "צפונה", "מערבית", "דרומית", "ונותן", "מערבה", "דרומה"]) ∧
    ((firstCorner s = true ∨ secondCorner s = true) ∧ firstCorner s ≠ secondCorner s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheMiddleStepAndOppositeCorners
