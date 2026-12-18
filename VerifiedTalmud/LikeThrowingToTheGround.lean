import VerifiedTalmud.Catalog
/-! 7b:6. The flag says whether below ten handbreadths. Like the ground. -/
namespace Talmud.LikeThrowingToTheGround
open Catalog

def words : List String := ["תנן", "הזורק", "ד'", "אמות", "בכותל", "למעל'", "מי'", "כזורק", "באויר", "למטה", "מי'", "טפחים", "כזורק", "בארץ", "והוינן", "בה", "מאי", "כזורק", "בארץ", "והא", "לא", "נח"]

abbrev rested3367 (belowTen : Bool) : Bool := belowTen

theorem textualCase  :
    ((words.drop 5).take 4 = ["למעל'", "מי'", "כזורק", "באויר"]) ∧
    (rested3367 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["למטה", "מי'", "טפחים", "כזורק", "בארץ"]) ∧
    (rested3367 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeThrowingToTheGround
