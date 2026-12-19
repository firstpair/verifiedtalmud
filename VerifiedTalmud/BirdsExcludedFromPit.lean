import VerifiedTalmud.Catalog
/-! 54a:4. Carcass impure by touch. The flag says whether a bird. -/
namespace Talmud.BirdsExcludedFromPit
open Catalog

def words : List String := ["אי", "מה", "הפרט", "מפורש", "דבר", "שנבלתה", "מטמאה", "במגע", "ובמשא", "אף", "כל", "דבר", "שנבלתה", "מטמאה", "במגע", "ובמשא", "אבל", "עופות", "לא"]

abbrev included4428 (bird : Bool) : Bool := !bird

theorem textualCase  :
    ((words.drop 9).take 7 = ["אף", "כל", "דבר", "שנבלתה", "מטמאה", "במגע", "ובמשא"]) ∧
    (included4428 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["אבל", "עופות", "לא"]) ∧
    (included4428 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirdsExcludedFromPit
