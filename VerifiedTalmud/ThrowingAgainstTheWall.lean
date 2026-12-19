import VerifiedTalmud.Catalog
/-! 96b:8. The flag says whether above ten. Liable. -/
namespace Talmud.ThrowingAgainstTheWall
open Catalog

def words : List String := ["והא", "דתנן", "הזורק", "ד'", "אמות", "בכותל", "למעלה", "מי'", "טפחים", "כזורק", "באויר", "למטה", "מי'", "טפחים", "כזורק", "בארץ", "והזורק", "בארץ", "ד'", "אמות", "חייב"]

abbrev liable3666 (aboveTen : Bool) : Bool := !aboveTen

theorem textualCase  :
    ((words.drop 5).take 6 = ["בכותל", "למעלה", "מי'", "טפחים", "כזורק", "באויר"]) ∧
    (liable3666 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["והזורק", "בארץ", "ד'", "אמות", "חייב"]) ∧
    (liable3666 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThrowingAgainstTheWall
