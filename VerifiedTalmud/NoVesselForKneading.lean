import VerifiedTalmud.Catalog
/-! 57b:11. The flag says whether the Torah requires that vessel. It is required, so a profane one disqualifies. -/
namespace Talmud.NoVesselForKneading
open Catalog

def words : List String := ["הכי", "השתא", "בשלמא", "ביסא", "לא", "כתב", "רחמנא", "דלעביד", "ביסא", "למילש", "ביה", "כי", "לש", "לה", "על", "גבי", "קטבליא", "לית", "לן", "בה", "אלא", "עשרון", "כיון", "דאמר", "רחמנא", "עביד", "עשרון", "וכייל", "ביה", "שביק", "עשרון", "דקודש", "וכייל", "בעשרון", "דחול"]

abbrev disqualified2610 (vesselRequired : Bool) : Bool := vesselRequired

theorem textualCase  :
    ((words.drop 2).take 9 = ["בשלמא", "ביסא", "לא", "כתב", "רחמנא", "דלעביד", "ביסא", "למילש", "ביה"]) ∧
    (disqualified2610 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["אלא", "עשרון", "כיון", "דאמר", "רחמנא", "עביד", "עשרון", "וכייל", "ביה"]) ∧
    (disqualified2610 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoVesselForKneading
