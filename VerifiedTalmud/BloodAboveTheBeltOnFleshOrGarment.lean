import VerifiedTalmud.Catalog
/-! 57b:22. When she jumped backward, blood found on her flesh certainly came from her body; flags: found on her flesh, she jumped. Had it come from her body it would be on her flesh; found on the garment it came from elsewhere. -/
namespace Talmud.BloodAboveTheBeltOnFleshOrGarment
open Catalog

def words : List String := ["ואיבעית", "אימא", "מחגור", "ולמעלה", "כגון", "דאזדקרה", "על", "בשרה", "ודאי", "מגופה", "אתאי", "דאי", "מעלמא", "אתאי", "על", "חלוקה", "איבעי", "ליה", "אשתכוחי", "על", "חלוקה", "מעלמא", "אתאי", "דאי", "מגופה", "אתאי", "על", "בשרה", "איבעי", "ליה", "אשתכוחי"]

abbrev fromBody (onFlesh jumped : Bool) : Bool := jumped && onFlesh

theorem textualCase (a : Bool) :
    ((words.drop 8).take 3 = ["ודאי", "מגופה", "אתאי"]) ∧
    (fromBody a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 19).take 4 = ["על", "חלוקה", "מעלמא", "אתאי"]) ∧
    (fromBody false true = false ∧ fromBody true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodAboveTheBeltOnFleshOrGarment
