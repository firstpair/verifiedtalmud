import VerifiedTalmud.Catalog
/-! 18b:15. Count the times she becomes a sota. She drinks again. -/
namespace Talmud.DrinksAndRepeats
open Catalog

def words : List String := ["ת\"ר", "(במדבר", "ה,", "כט)", "זאת", "תורת", "הקנאות", "מלמד", "שהאשה", "שותה", "ושונה"]

abbrev drinks2785 (times : Nat) : Bool := times ≥ 1

theorem textualCase  :
    ((words.drop 4).take 3 = ["זאת", "תורת", "הקנאות"]) ∧
    (drinks2785 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["מלמד", "שהאשה", "שותה", "ושונה"]) ∧
    (drinks2785 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DrinksAndRepeats
