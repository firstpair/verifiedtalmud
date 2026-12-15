import VerifiedTalmud.Catalog
/-! 85b:8–9. Represent each inference by whether it counts the threshold itself as inside. Distinguish courtyard gates from ordinary Jerusalem gates and follow the aligned explanation of their sanctity. -/
namespace Talmud.TwoInferencesAboutTheDoorway
open Catalog

def paragraph8 : List String := ["הא", "גופא", "קשיא", "אמרת", "מן", "האגף", "ולפנים", "כלפנים", "הא", "אגף", "עצמו", "כלחוץ", "אימא", "סיפא", "מן", "האגף", "ולחוץ", "כלחוץ", "הא", "אגף", "עצמו", "כלפנים"]
def paragraph9 : List String := ["לא", "קשיא", "כאן", "בשערי", "עזרה", "כאן", "בשערי", "ירושלים"]

def words : List String := paragraph8 ++ paragraph9
abbrev insideGate (courtyard : Bool) := courtyard
abbrev inferredInside (latterClause : Bool) := latterClause

theorem textualCase (c : Bool) :
    ((words.drop 8).take 4 = ["הא", "אגף", "עצמו", "כלחוץ"] ∧
     (words.drop 18).take 4 = ["הא", "אגף", "עצמו", "כלפנים"]) ∧
    (¬ (insideGate c = inferredInside false ∧ insideGate c = inferredInside true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (first last : Bool) :
    ((words.drop 24).take 6 = ["כאן", "בשערי", "עזרה", "כאן", "בשערי", "ירושלים"]) ∧
    (insideGate first = inferredInside false ∧ insideGate last = inferredInside true ↔ first = false ∧ last = true) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases last <;> decide

end Talmud.TwoInferencesAboutTheDoorway
