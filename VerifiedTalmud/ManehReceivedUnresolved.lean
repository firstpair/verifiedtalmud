import VerifiedTalmud.Catalog
/-! 66b:9. Asked. Unresolved. -/
namespace Talmud.ManehReceivedUnresolved
open Catalog

def words : List String := ["את\"ל", "מנה", "המתקבל", "יום", "ראשון", "או", "כל", "יום", "ויום", "את\"ל", "כל", "יום", "ויום", "שבת", "ראשונה", "או", "כל", "שבת", "ושבת", "את\"ל", "כל", "שבת", "ושבת", "חדש", "ראשון", "או", "כל", "חדש", "וחדש", "את\"ל", "כל", "חדש", "וחדש", "שנה", "ראשונה", "או", "כל", "שנה", "ושנה", "תיקו"]

abbrev resolved4730 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["את\"ל", "מנה", "המתקבל", "יום", "ראשון"]) ∧
    (resolved4730 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 7 = ["שנה", "ראשונה", "או", "כל", "שנה", "ושנה", "תיקו"]) ∧
    (resolved4730 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ManehReceivedUnresolved
