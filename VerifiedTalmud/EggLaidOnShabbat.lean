import VerifiedTalmud.Catalog
/-! 3b:4. Not moved. No. -/
namespace Talmud.EggLaidOnShabbat
open Catalog

def words : List String := ["מיתיבי", "אחד", "ביצה", "שנולדה", "בשבת", "ואחד", "ביצה", "שנולדה", "ביום", "טוב", "אין", "מטלטלין", "אותה", "לא", "לכסות", "בה", "את", "הכלי", "ולא", "לסמוך", "בה", "כרעי", "המטה"]

abbrev movable3769 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 9 = ["אחד", "ביצה", "שנולדה", "בשבת", "ואחד", "ביצה", "שנולדה", "ביום", "טוב"]) ∧
    (movable3769 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 8 = ["אין", "מטלטלין", "אותה", "לא", "לכסות", "בה", "את", "הכלי"]) ∧
    (movable3769 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggLaidOnShabbat
