import VerifiedTalmud.Catalog
/-! 42a:8. Washes. No. -/
namespace Talmud.NaziriteWashesNotCombs
open Catalog

def words : List String := ["מתני'", "נזיר", "חופף", "ומפספס", "אבל", "לא", "סורק:"]

abbrev combs4947 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 3 = ["נזיר", "חופף", "ומפספס"]) ∧
    (combs4947 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["אבל", "לא", "סורק:"]) ∧
    (combs4947 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteWashesNotCombs
