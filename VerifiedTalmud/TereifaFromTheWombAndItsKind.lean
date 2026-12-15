import VerifiedTalmud.Catalog
/-! 136a:9. The first flag says its kind can be slaughtered, the second that it was ever fit. Although it was never fit, its kind is subject to slaughter. Here the kind has no slaughter at all, so the comparison fails. -/
namespace Talmud.TereifaFromTheWombAndItsKind
open Catalog

def words : List String := ["וכ\"ת", "טרפה", "מבטן", "מאי", "איכא", "למימר", "התם", "יש", "במינה", "שחיטה", "הכא", "אין", "במינה", "שחיטה"]

abbrev purifiedBySlaughter (kindHasSlaughter everFit : Bool) : Bool := kindHasSlaughter || (everFit && kindHasSlaughter)

theorem textualCase (e : Bool) :
    ((words.drop 6).take 4 = ["התם", "יש", "במינה", "שחיטה"]) ∧
    (purifiedBySlaughter true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 10).take 4 = ["הכא", "אין", "במינה", "שחיטה"]) ∧
    (purifiedBySlaughter false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TereifaFromTheWombAndItsKind
