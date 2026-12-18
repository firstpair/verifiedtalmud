import VerifiedTalmud.Catalog
/-! 4a:13. The flag says whether the item is where it was found. Suspended, not burned. -/
namespace Talmud.WhereTheyWereFound
open Catalog

def words : List String := ["וכי", "תימא", "כשעת", "מציאתן", "בין", "לקולא", "בין", "לחומרא", "ובמקום", "מציאתן", "אבל", "שלא", "במקום", "מציאתן", "משרף", "לא", "שרפינן", "מתלא", "תלינן"]

abbrev burned2969 (sameplace : Bool) : Bool := sameplace

theorem textualCase  :
    ((words.drop 0).take 4 = ["וכי", "תימא", "כשעת", "מציאתן"]) ∧
    (burned2969 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["משרף", "לא", "שרפינן", "מתלא", "תלינן"]) ∧
    (burned2969 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheyWereFound
