import VerifiedTalmud.Catalog
/-! 82a:19. Asked. Four or five. -/
namespace Talmud.FourOrFiveKav
open Catalog

def words : List String := ["וכמה", "כבר", "ארבע", "כבר", "חמש"]

abbrev kav5101 : Nat := 4

theorem textualCase  :
    ((words.drop 0).take 1 = ["וכמה"]) ∧
    (kav5101 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 4 = ["כבר", "ארבע", "כבר", "חמש"]) ∧
    (kav5101 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourOrFiveKav
