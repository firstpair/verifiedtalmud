import VerifiedTalmud.Catalog
/-! 94b:10. Karet offenses. Voice offering. -/
namespace Talmud.UnwittingKaretOffenses
open Catalog

def words : List String := ["שכן", "מכפרין", "על", "חייבי", "כריתות", "בחטאת", "דשמיעת", "הקול"]

abbrev atones5062 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["שכן", "מכפרין", "על", "חייבי", "כריתות"]) ∧
    (atones5062 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["בחטאת", "דשמיעת", "הקול"]) ∧
    (atones5062 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnwittingKaretOffenses
