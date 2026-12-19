import VerifiedTalmud.Catalog
/-! 57a:8. Squared. No. -/
namespace Talmud.RoundCityNotSquared
open Catalog

def words : List String := ["במתא", "עיגולתא", "והא", "ריבעוה", "אימור", "דאמרינן", "חזינן", "כמאן", "דמרבעא", "רבועי", "ודאי", "מי", "מרבענא"]

abbrev squared4507 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["במתא", "עיגולתא", "והא", "ריבעוה"]) ∧
    (squared4507 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["רבועי", "ודאי", "מי", "מרבענא"]) ∧
    (squared4507 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RoundCityNotSquared
