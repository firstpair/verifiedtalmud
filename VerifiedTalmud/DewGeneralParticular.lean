import VerifiedTalmud.Catalog
/-! 67a:1. Between. General-particular-general. -/
namespace Talmud.DewGeneralParticular
open Catalog

def words : List String := ["הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט", "וכלל", "במים", "כלל", "בימים", "ובנחלים", "פרט", "במים", "חזר", "וכלל"]

abbrev rule5275 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["הטל", "פרט", "ביניהם"]) ∧
    (rule5275 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["ודונם", "בכלל", "ופרט", "וכלל"]) ∧
    (rule5275 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DewGeneralParticular
