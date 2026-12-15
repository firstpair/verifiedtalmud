import VerifiedTalmud.Catalog
/-! 59b:7. The first flag marks that the new step is an action, the second that the earlier status was made by action. An action undoes the status made by action and by thought alike. A thought cannot undo an action, but Reish Lakish argues it should at least undo a status made by thought; this models his expectation, against which he objects to Rabbi Yoḥanan. -/
namespace Talmud.ThoughtUndoingThought
open Catalog

def words : List String := ["איתיביה", "ריש", "לקיש", "כל", "הכלים", "יורדים", "לידי", "טומאתן", "במחשבה", "ואין", "עולין", "מטומאתן", "אלא", "בשינוי", "מעשה", "מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה", "מחשבה", "אינה", "מוציאה", "לא", "מיד", "מעשה", "ולא", "מיד", "מחשבה", "בשלמא", "מיד", "מעשה", "לא", "מפקה", "לא", "אתי", "דיבור", "ומבטל", "מעשה", "אלא", "מיד", "מחשבה", "מיהא", "תפיק"]

abbrev expectsUndo (newIsAction priorIsAction : Bool) : Bool := newIsAction || !priorIsAction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 6 = ["מעשה", "מוציא", "מיד", "מעשה", "ומיד", "מחשבה"]) ∧
    (expectsUndo true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 40).take 5 = ["אלא", "מיד", "מחשבה", "מיהא", "תפיק"]) ∧
    (expectsUndo false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThoughtUndoingThought
