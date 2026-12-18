import VerifiedTalmud.Catalog
/-! 134a:10. The flag says whether he claims a son. Not credible. -/
namespace Talmud.MySonOrMyBrother
open Catalog

def words : List String := ["מתני׳", "האומר", "זה", "בני", "נאמן", "זה", "אחי", "אינו", "נאמן", "ויטול", "עמו", "בחלקו"]

abbrev credible3402 (son : Bool) : Bool := son

theorem textualCase  :
    ((words.drop 0).take 5 = ["מתני׳", "האומר", "זה", "בני", "נאמן"]) ∧
    (credible3402 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 7 = ["זה", "אחי", "אינו", "נאמן", "ויטול", "עמו", "בחלקו"]) ∧
    (credible3402 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MySonOrMyBrother
