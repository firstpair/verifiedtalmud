import VerifiedTalmud.Catalog
/-! 69b:14. Follow the latter. All the more. -/
namespace Talmud.AFortioriPermitted
open Catalog

def words : List String := ["ומה", "התם", "דלהאי", "איסורא", "ולהאי", "איסורא", "בתרא", "דידיה", "שדינן", "ליה", "הכא", "דלהאי", "איסורא", "ולהאי", "היתירא", "לא", "כל", "שכן"]

abbrev follows4545 : Bool := true

theorem textualCase  :
    ((words.drop 6).take 4 = ["בתרא", "דידיה", "שדינן", "ליה"]) ∧
    (follows4545 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["לא", "כל", "שכן"]) ∧
    (follows4545 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AFortioriPermitted
