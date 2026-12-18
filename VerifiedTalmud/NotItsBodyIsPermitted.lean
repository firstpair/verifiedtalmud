import VerifiedTalmud.Catalog
/-! 69a:1. The flag says whether it is part of the body. The Gemara asks. -/
namespace Talmud.NotItsBodyIsPermitted
open Catalog

def words : List String := ["זה", "הכלל", "דבר", "שגופה", "אסור", "ושאינה", "גופה", "מותר", "שאין", "גופה", "לאתויי", "מאי", "לאו", "לאתויי", "כה\"ג"]

abbrev permitted3242 (body : Bool) : Bool := !body

theorem textualCase  :
    ((words.drop 0).take 8 = ["זה", "הכלל", "דבר", "שגופה", "אסור", "ושאינה", "גופה", "מותר"]) ∧
    (permitted3242 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["שאין", "גופה", "לאתויי", "מאי"]) ∧
    (permitted3242 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotItsBodyIsPermitted
