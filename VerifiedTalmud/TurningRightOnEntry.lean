import VerifiedTalmud.Catalog
/-! 15b:14. Model the priest’s stated turn on entry as a quarter-turn in a four-direction frame. The distinction is independent of the starting heading. Model each turn in the maxim by the same local operation. Four applications restore the original heading and two never do. No four-turn route is asserted in the text. -/
namespace Talmud.TurningRightOnEntry
open Catalog

def words : List String := ["נכנס", "להיכל", "ופנה", "לימינו", "וכו'", "מ\"ט", "דאמר", "מר", "כל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין"]


inductive Facing where
  | north | east | south | west
  deriving DecidableEq
def right : Facing → Facing
  | .north => .east
  | .east => .south
  | .south => .west
  | .west => .north
def left (f : Facing) := right (right (right f))

theorem directionIndependent (f : Facing) :
    ((words.drop 0).take 4 = ["נכנס", "להיכל", "ופנה", "לימינו"]) ∧
    (right f ≠ f ∧ right f ≠ left f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem repeatedTurns (f : Facing) :
    ((words.drop 8).take 9 = ["כל", "פינות", "שאתה", "פונה", "לא", "יהו", "אלא", "דרך", "ימין"]) ∧
    (right (right (right (right f))) = f ∧ right (right f) ≠ f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TurningRightOnEntry
