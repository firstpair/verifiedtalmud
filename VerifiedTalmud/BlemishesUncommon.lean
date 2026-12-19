import VerifiedTalmud.Catalog
/-! 53b:5. Possible. Not common. -/
namespace Talmud.BlemishesUncommon
open Catalog

def words : List String := ["הכא", "נמי", "אפשר", "בלקוחין", "כיון", "דאיהו", "שדי", "ביה", "מומא", "בכולי", "עדריה", "ושכיחי", "מומי", "דפסילי", "בקדשים", "דאפי'", "דוקין", "שבעין", "נמי", "פסלי", "לא", "שכיחי:"]

abbrev common4325 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["הכא", "נמי", "אפשר", "בלקוחין"]) ∧
    (common4325 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 2 = ["לא", "שכיחי:"]) ∧
    (common4325 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishesUncommon
