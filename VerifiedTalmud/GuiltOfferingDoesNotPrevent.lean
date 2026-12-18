import VerifiedTalmud.Catalog
/-! 18b:10. The flag says whether the offering is his guilt offering. The verse teaches otherwise. -/
namespace Talmud.GuiltOfferingDoesNotPrevent
open Catalog

def words : List String := ["מאי", "טעמייהו", "דרבנן", "דתניא", "(במדבר", "ו,", "יב)", "והזיר", "לה'", "את", "ימי", "נזרו", "והביא", "כבש", "בן", "שנתו", "לאשם", "מה", "ת\"ל", "לפי", "שמצינו", "שכל", "אשמות", "שבתורה", "שהן", "מעכבין", "יכול", "אף", "זה", "מעכבו"]

abbrev precludes2763 (guilt : Bool) : Bool := !guilt

theorem textualCase  :
    ((words.drop 0).take 3 = ["מאי", "טעמייהו", "דרבנן"]) ∧
    (precludes2763 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 4 = ["יכול", "אף", "זה", "מעכבו"]) ∧
    (precludes2763 true = false ∧ precludes2763 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GuiltOfferingDoesNotPrevent
