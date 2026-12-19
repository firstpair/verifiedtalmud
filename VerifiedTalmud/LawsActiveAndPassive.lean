import VerifiedTalmud.Catalog
/-! 59a:1. Counted. Both. -/
namespace Talmud.LawsActiveAndPassive
open Catalog

def words : List String := ["והא", "דינין", "קום", "עשה", "הוא", "וקא", "חשיב", "קום", "עשה", "ושב", "אל", "תעשה", "נינהו"]

abbrev both4306 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["והא", "דינין", "קום", "עשה", "הוא"]) ∧
    (both4306 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 6 = ["קום", "עשה", "ושב", "אל", "תעשה", "נינהו"]) ∧
    (both4306 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LawsActiveAndPassive
