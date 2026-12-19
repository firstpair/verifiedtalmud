import VerifiedTalmud.Catalog
/-! 26a:1. The flag says whether unwitting. Not accepted. -/
namespace Talmud.ImpureBloodSprinkled
open Catalog

def words : List String := ["ת\"ש", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה", "הכי", "קאמר", "דם", "שנטמא", "וזרקו", "בין", "בשוגג", "בין", "במזיד", "נטמא", "בשוגג", "הורצה", "במזיד", "לא", "הורצה:"]

abbrev accepted3845 (unwitting : Bool) : Bool := unwitting

theorem textualCase  :
    ((words.drop 18).take 3 = ["נטמא", "בשוגג", "הורצה"]) ∧
    (accepted3845 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 3 = ["במזיד", "לא", "הורצה:"]) ∧
    (accepted3845 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureBloodSprinkled
