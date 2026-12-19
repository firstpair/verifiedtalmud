import VerifiedTalmud.Catalog
/-! 5b:6–9. Hold possible burial fixed. Test for a bough spreading over the ground and a stone jutting from a wall independently. Neither condition itself establishes a grave. Count whole cubits beyond the grave, with the end of the hundredth cubit included. This tests extent only, leaving the ensuing question about overhang impurity open. -/
namespace Talmud.TwoKindsOfOverhangAndTheFurrow
open Catalog

def paragraph6 : List String := ["ואלו", "הן", "הספיקות", "סככות", "ופרעות"]
def paragraph7 : List String := ["סככות", "אילן", "המיסך", "על", "הארץ"]
def paragraph8 : List String := ["פרעות", "אבנים", "פרועות", "היוצאות", "מן", "הגדר"]
def paragraph9 : List String := ["בית", "הפרס", "כדתנן", "החורש", "את", "הקבר", "הרי", "הוא", "עושה", "בית", "הפרס", "וכמה", "הוא", "עושה", "מלא", "מענה", "מאה", "אמה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
inductive Source where
  | tree | wall | plowed
  deriving DecidableEq
def canopy (branch stone : Bool) (s : Source) := match s with
  | .tree => branch
  | .wall => stone
  | .plowed => false
def furrow (distance : Nat) := 0 < distance ∧ distance ≤ 100

theorem textualCase (b s : Bool) :
    ((words.drop 0).take 5 = ["ואלו", "הן", "הספיקות", "סככות", "ופרעות"] ∧
     (words.drop 5).take 5 = ["סככות", "אילן", "המיסך", "על", "הארץ"] ∧
     (words.drop 10).take 6 = ["פרעות", "אבנים", "פרועות", "היוצאות", "מן", "הגדר"]) ∧
    (canopy b s .tree ≠ canopy b s .wall ↔ b ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (offset : Nat) :
    ((words.drop 19).take 15 = ["החורש", "את", "הקבר", "הרי", "הוא", "עושה", "בית", "הפרס", "וכמה", "הוא", "עושה", "מלא", "מענה", "מאה", "אמה"]) ∧
    ((furrow (offset + 1) ↔ offset < 100) ∧ ¬ furrow (101 + offset)) := by
  refine ⟨by decide, ?_⟩
  unfold furrow
  omega

end Talmud.TwoKindsOfOverhangAndTheFurrow
