import VerifiedTalmud.Catalog
/-! 13a:5. The flag says whether the reeds are of the spade kind. Reeds of spades. -/
namespace Talmud.ReedsOfSpades
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "קנים", "ודוקרנין", "מסככין", "בהן", "קנים", "פשיטא", "אימא", "קנים", "של", "דוקרנין", "מסככין", "בהן"]

abbrev fit2642 (spadeReeds : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 3).take 4 = ["קנים", "ודוקרנין", "מסככין", "בהן"]) ∧
    (fit2642 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["אימא", "קנים", "של", "דוקרנין", "מסככין", "בהן"]) ∧
    (fit2642 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReedsOfSpades
