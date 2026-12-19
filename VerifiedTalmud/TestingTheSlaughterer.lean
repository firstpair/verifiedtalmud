import VerifiedTalmud.Catalog
/-! 4a:1. The flag says whether he ate. Forbidden. -/
namespace Talmud.TestingTheSlaughterer
open Catalog

def words : List String := ["דקוריא", "של", "צפרים", "קוטע", "ראשו", "של", "אחד", "מהן", "ונותן", "לו", "אכלו", "מותר", "לאכול", "משחיטתו", "ואם", "לאו", "אסור", "לאכול", "משחיטתו"]

abbrev permitted3542 (ate : Bool) : Bool := ate

theorem textualCase  :
    ((words.drop 3).take 11 = ["קוטע", "ראשו", "של", "אחד", "מהן", "ונותן", "לו", "אכלו", "מותר", "לאכול", "משחיטתו"]) ∧
    (permitted3542 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["ואם", "לאו", "אסור", "לאכול", "משחיטתו"]) ∧
    (permitted3542 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TestingTheSlaughterer
