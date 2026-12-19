import VerifiedTalmud.Catalog
/-! 76b:8. The flag says whether the tenth measure. Valid. -/
namespace Talmud.SeahMeasureValid
open Catalog

def words : List String := ["תנו", "רבנן", "כל", "המנחות", "שריבה", "במדת", "עשרונן", "או", "שמיעט", "במדת", "עשרון", "פסולות", "ריבה", "במדת", "סאין", "שלהן", "או", "שמיעט", "במדת", "סאין", "שלהן", "כשרות:"]

abbrev valid4859 (tenth : Bool) : Bool := !tenth

theorem textualCase  :
    ((words.drop 2).take 5 = ["כל", "המנחות", "שריבה", "במדת", "עשרונן"]) ∧
    (valid4859 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 10 = ["ריבה", "במדת", "סאין", "שלהן", "או", "שמיעט", "במדת", "סאין", "שלהן", "כשרות:"]) ∧
    (valid4859 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeahMeasureValid
