import VerifiedTalmud.Catalog
/-! 23a:16. Rav. His explanation. -/
namespace Talmud.RavSaid
open Catalog

def words : List String := ["אמר", "רב"]

abbrev speaker3412 : String := "Rav"

theorem textualCase  :
    ((words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (speaker3412 = "Rav") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 2 = ["אמר", "רב"]) ∧
    (speaker3412 = "Rav") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSaid
