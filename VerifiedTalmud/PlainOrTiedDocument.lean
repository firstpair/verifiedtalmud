import VerifiedTalmud.Catalog
/-! 49a:3. He asked for a plain document and got a tied one; the flag says whether his request was a strict requirement. One holds he insisted; the other that he only indicated the place. -/
namespace Talmud.PlainOrTiedDocument
open Catalog

def words : List String := ["כי", "פליגי", "באתרא", "דנהיגי", "בין", "בפשוט", "בין", "במקושר", "ואמר", "ליה", "עביד", "לי", "פשוט", "ואזל", "ועבד", "ליה", "מקושר", "מר", "סבר", "קפידא", "ומר", "סבר", "מראה", "מקום", "הוא", "לו"]

abbrev valid2534 (particular : Bool) : Bool := !particular

theorem textualCase  :
    ((words.drop 8).take 9 = ["ואמר", "ליה", "עביד", "לי", "פשוט", "ואזל", "ועבד", "ליה", "מקושר"]) ∧
    (valid2534 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 9 = ["מר", "סבר", "קפידא", "ומר", "סבר", "מראה", "מקום", "הוא", "לו"]) ∧
    (valid2534 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlainOrTiedDocument
