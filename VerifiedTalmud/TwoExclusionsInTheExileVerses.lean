import VerifiedTalmud.Catalog
/-! 7b:3. Treat the two descriptions as separate textual grounds. Passing both exclusions alone does not decide exile. This encodes the baraita before the subsequent discussion specifies the categories of intent. -/
namespace Talmud.TwoExclusionsInTheExileVerses
open Catalog

def words : List String := ["תנו", "רבנן", "(במדבר", "לה,", "יא)", "בשגגה", "פרט", "למזיד", "(דברים", "יט,", "ד)", "בבלי", "דעת", "פרט", "למתכוין"]

abbrev survives2062 (deliberate intended : Bool) := !deliberate && !intended

theorem textualCase (d i : Bool) :
    ((words.drop 5).take 3 = ["בשגגה", "פרט", "למזיד"] ∧
     (words.drop 11).take 4 = ["בבלי", "דעת", "פרט", "למתכוין"]) ∧
    (survives2062 d i ≠ (!d) ↔ d = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (d i : Bool) :
    ((words.drop 11).take 4 = ["בבלי", "דעת", "פרט", "למתכוין"]) ∧
    (survives2062 d i = false ↔ d = true ∨ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.TwoExclusionsInTheExileVerses
