import VerifiedTalmud.Catalog
/-! 102a:14. The arches already constitute a temporary tent. Spreading the mat qualifies as an extension. Without the existing structure this particular justification is unavailable. -/
namespace Talmud.ExtendingTheExistingTemporaryTent
open Catalog

def words : List String := ["מאי", "טעמא", "מוסיף", "על", "אהל", "עראי", "הוא", "ושפיר", "דמי"]

abbrev extension415 (existing spread : Bool) := existing && spread

theorem textualCase  :
    ((words.drop 2).take 7 = ["מוסיף", "על", "אהל", "עראי", "הוא", "ושפיר", "דמי"]) ∧
    (extension415 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 2).take 5 = ["מוסיף", "על", "אהל", "עראי", "הוא"]) ∧
    (extension415 e true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ExtendingTheExistingTemporaryTent
