import VerifiedTalmud.Catalog
/-! 4a:6. The flag says whether it was intentional. Before stoning. -/
namespace Talmud.BeforeStoning
open Catalog

def words : List String := ["אלא", "במזיד", "קודם", "שיבא", "לידי", "איסור", "סקילה", "מיבעי", "ליה"]

abbrev wording3108 (intentional : Bool) : String := if intentional then "stoning" else "sin offering"

theorem textualCase  :
    ((words.drop 0).take 2 = ["אלא", "במזיד"]) ∧
    (wording3108 true = "stoning") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["קודם", "שיבא", "לידי", "איסור", "סקילה", "מיבעי", "ליה"]) ∧
    (wording3108 true = "stoning") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeforeStoning
