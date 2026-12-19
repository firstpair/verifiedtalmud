import VerifiedTalmud.Catalog
/-! 41b:4. The flag says whether the prohibition is specific. Not specific like muzzling. -/
namespace Talmud.GeneralProhibitionNoLashes
open Catalog

def words : List String := ["איכא", "דאמרי", "חדא", "נמי", "לא", "לקי", "דלא", "מייחד", "לאויה", "כלאו", "דחסימה"]

abbrev lashes3551 (specific : Bool) : Bool := specific

theorem textualCase  :
    ((words.drop 0).take 6 = ["איכא", "דאמרי", "חדא", "נמי", "לא", "לקי"]) ∧
    (lashes3551 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["דלא", "מייחד", "לאויה", "כלאו", "דחסימה"]) ∧
    (lashes3551 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GeneralProhibitionNoLashes
