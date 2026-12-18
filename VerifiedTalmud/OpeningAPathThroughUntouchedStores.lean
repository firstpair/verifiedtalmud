import VerifiedTalmud.Catalog
/-! 127a:2. For an unopened store, distinguish moving the baskets by hand from nudging them with the feet during entry or exit. Model only the latter allowance. The apparent contradiction disappears once the manner of movement is specified. Passing through does not authorize moving by hand. -/
namespace Talmud.OpeningAPathThroughUntouchedStores
open Catalog

def words : List String := ["ת\"ר", "אין", "מתחילין", "באוצר", "תחילה", "אבל", "עושה", "בו", "שביל", "כדי", "שיכנס", "ויצא", "עושה", "בו", "שביל", "והא", "אמרת", "אין", "מתחילין", "הכי", "קאמר", "עושה", "בו", "שביל", "ברגליו", "בכניסתו", "וביציאתו"]

abbrev pass1597 (inTransit byHand : Bool) := inTransit && !byHand

theorem textualCase (t h : Bool) :
    ((words.drop 1).take 4 = ["אין", "מתחילין", "באוצר", "תחילה"] ∧
     (words.drop 21).take 6 = ["עושה", "בו", "שביל", "ברגליו", "בכניסתו", "וביציאתו"]) ∧
    (pass1597 t h = true ↔ t = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem consequence (t : Bool) :
    ((words.drop 12).take 7 = ["עושה", "בו", "שביל", "והא", "אמרת", "אין", "מתחילין"]) ∧
    (pass1597 t true = false ∧ (pass1597 t false = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.OpeningAPathThroughUntouchedStores
