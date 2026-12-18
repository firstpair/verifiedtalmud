import VerifiedTalmud.Catalog
/-! 52b:7. The flag says whether a mere possessor. Not needed. -/
namespace Talmud.GiftAndDivisionNoTime
open Catalog

def words : List String := ["במה", "דברים", "אמורים", "במחזיק", "אבל", "בנותן", "מתנה", "והאחין", "שחלקו", "וכו':", "אטו", "כל", "הני", "דאמרינן", "לאו", "בני", "חזקה", "נינהו"]

abbrev timeNeeded3397 (possessor : Bool) : Bool := possessor

theorem textualCase  :
    ((words.drop 0).take 4 = ["במה", "דברים", "אמורים", "במחזיק"]) ∧
    (timeNeeded3397 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["אבל", "בנותן", "מתנה", "והאחין", "שחלקו", "וכו':"]) ∧
    (timeNeeded3397 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftAndDivisionNoTime
