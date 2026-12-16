import VerifiedTalmud.Catalog
/-! 46a:7. On their reading the false account of origin defeats the oath. Concern for sanctity of the Name can still supply a reason for restraint. Holding the independent reason fixed, both possible oath statuses predict restraint. The conduct therefore cannot settle the dispute by itself. -/
namespace Talmud.TheGibeoniteOathAndTheIndependentReason
open Catalog

def words : List String := ["ורבנן", "התם", "מי", "חלה", "שבועה", "עילוייהו", "כלל", "כיון", "דאמרו", "להו", "מארץ", "רחוקה", "באנו", "ולא", "באו", "לא", "חיילה", "שבועה", "עילוייהו", "כלל", "והאי", "דלא", "קטלינהו", "משום", "קדושת", "השם"]

abbrev restraint170 (binding sanctity : Bool) := binding || sanctity

theorem textualCase (s : Bool) :
    ((words.drop 10).take 10 = ["מארץ", "רחוקה", "באנו", "ולא", "באו", "לא", "חיילה", "שבועה", "עילוייהו", "כלל"] ∧
     (words.drop 23).take 3 = ["משום", "קדושת", "השם"]) ∧
    (restraint170 false s = s ∧ restraint170 false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    ((words.drop 20).take 6 = ["והאי", "דלא", "קטלינהו", "משום", "קדושת", "השם"]) ∧
    (restraint170 b true = restraint170 (!b) true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheGibeoniteOathAndTheIndependentReason
