import VerifiedTalmud.Catalog
/-! 42b:4. The cloak account treats attachment as completion. The personal account also requires wearing the garment. This supplies the distinction for the blessing at attachment. Assume a garment requiring fringes. Wearing aligns the two tests but leaves attachment necessary under both. -/
namespace Talmud.FringesAsGarmentOrPersonalObligation
open Catalog

def words : List String := ["ובציצית", "בהא", "קמיפלגי", "מר", "סבר", "חובת", "טלית", "הוא", "ומר", "סבר", "חובת", "גברא", "הוא"]

abbrev completed179 (attached worn : Bool) := (attached, attached && worn)

theorem textualCase (a w : Bool) :
    ((words.drop 3).take 10 = ["מר", "סבר", "חובת", "טלית", "הוא", "ומר", "סבר", "חובת", "גברא", "הוא"]) ∧
    ((completed179 a w).1 ≠ (completed179 a w).2 ↔ a = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a : Bool) :
    ((words.drop 10).take 3 = ["חובת", "גברא", "הוא"]) ∧
    (completed179 a true = (a,a) ∧ completed179 false a = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FringesAsGarmentOrPersonalObligation
