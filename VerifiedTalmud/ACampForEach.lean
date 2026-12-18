import VerifiedTalmud.Catalog
/-! 117a:1–2. Camps excluded: 1 for corpse impurity, 2 for zavim. A camp for each. -/
namespace Talmud.ACampForEach
open Catalog

def paragraph1 : List String := ["נמצאו", "זבין", "וטמאי", "מתים", "משתלחין", "חוץ", "למחנה", "אחת", "והתורה", "אמרה", "(במדבר", "ה,", "ג)", "ולא", "יטמאו", "את", "מחניהם"]
def paragraph2 : List String := ["תן", "מחנה", "לזה", "ומחנה", "לזה"]

def words : List String := paragraph1 ++ paragraph2
abbrev camps2652 (corpseImpure : Bool) : Nat := if corpseImpure then 1 else 2

theorem textualCase  :
    ((words.drop 0).take 8 = ["נמצאו", "זבין", "וטמאי", "מתים", "משתלחין", "חוץ", "למחנה", "אחת"]) ∧
    (camps2652 true ≠ camps2652 false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["תן", "מחנה", "לזה", "ומחנה", "לזה"]) ∧
    (camps2652 true = 1 ∧ camps2652 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ACampForEach
