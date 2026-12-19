import VerifiedTalmud.Catalog
/-! 74a:4. The flag says whether he can tell. Cannot tell. -/
namespace Talmud.NotCapableOfTelling
open Catalog

def words : List String := ["שאני", "התם", "דאמר", "קרא", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "והאי", "לאו", "בר", "הגדה", "הוא", "כלל"]

abbrev liable3890 (canTell : Bool) : Bool := canTell

theorem textualCase  :
    ((words.drop 7).take 3 = ["אם", "לא", "יגיד"]) ∧
    (liable3890 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["והאי", "לאו", "בר", "הגדה", "הוא", "כלל"]) ∧
    (liable3890 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotCapableOfTelling
