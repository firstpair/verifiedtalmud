import VerifiedTalmud.Catalog
/-! 51b:11. Given an intention to continue to the second house, setting out supplies the traveler’s status for a verbal designation at the limit. The test isolates the verbal route. Eligibility to use that route still leaves the declaration to be made. -/
namespace Talmud.DepartureAndVerbalResidence
open Catalog

def words : List String := ["איהו", "כיון", "דנפקא", "ליה", "לאורחא", "הוה", "ליה", "עני"]

abbrev travel590 (departed onward declaration : Bool) := departed && onward && declaration

theorem textualCase (d : Bool) :
    ((words.drop 0).take 8 = ["איהו", "כיון", "דנפקא", "ליה", "לאורחא", "הוה", "ליה", "עני"]) ∧
    (travel590 d true true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    ((words.drop 0).take 8 = ["איהו", "כיון", "דנפקא", "ליה", "לאורחא", "הוה", "ליה", "עני"]) ∧
    (travel590 true true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.DepartureAndVerbalResidence
