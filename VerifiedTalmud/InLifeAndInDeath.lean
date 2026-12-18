import VerifiedTalmud.Catalog
/-! 109a:1. The flag says whether the vow covered his death. To his sons or brothers. -/
namespace Talmud.InLifeAndInDeath
open Catalog

def words : List String := ["בחייו", "ובמותו", "אם", "מת", "לא", "ירשנו", "ויחזיר", "לבניו", "או", "לאחיו", "ואם", "אין", "לו", "לוה", "ובעלי", "חוב", "באים", "ונפרעים:"]

abbrev inherits2728 (inDeath : Bool) : Bool := !inDeath

theorem textualCase  :
    ((words.drop 0).take 6 = ["בחייו", "ובמותו", "אם", "מת", "לא", "ירשנו"]) ∧
    (inherits2728 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ויחזיר", "לבניו", "או", "לאחיו"]) ∧
    (inherits2728 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InLifeAndInDeath
