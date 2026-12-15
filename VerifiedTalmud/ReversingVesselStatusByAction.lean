import VerifiedTalmud.Catalog
import VerifiedTalmud.ThoughtUndoingThought
/-! 14a:1. A qualifying physical alteration is the only modeled reversal. The decision records the original completion judgment. Choose exactly one route to completion and hold physical alteration absent. Track susceptibility to impurity. -/
namespace Talmud.ReversingVesselStatusByAction
open Catalog

def words : List String := ["יורדין", "לידי", "טומאה", "במחשבה", "ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה", "מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה", "מחשבה", "אינה", "מוציאה", "לא", "מיד", "מעשה", "ולא", "מיד", "מחשבה"]

abbrev susceptible (completedByAct decided change : Bool) := (completedByAct || decided) && !change

abbrev parallelWords := (words.drop 3).take 22

theorem textualCase (c : Bool) :
    ((words.drop 0).take 10 = ["יורדין", "לידי", "טומאה", "במחשבה", "ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה"] ∧
     parallelWords = ((Talmud.ThoughtUndoingThought.words).drop 8).take 22) ∧
    (susceptible false true c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 15 = ["מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה", "מחשבה", "אינה", "מוציאה", "לא", "מיד", "מעשה", "ולא", "מיד", "מחשבה"]) ∧
    (susceptible a (!a) false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReversingVesselStatusByAction
