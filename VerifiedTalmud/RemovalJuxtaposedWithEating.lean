import VerifiedTalmud.Catalog
/-! 5a:1. The flag says whether eating is forbidden. Juxtaposed with matza. -/
namespace Talmud.RemovalJuxtaposedWithEating
open Catalog

def words : List String := ["דהא", "איתקש", "השבתת", "שאור", "לאכילת", "חמץ", "ואכילת", "חמץ", "לאכילת", "מצה"]

abbrev removalTime3181 (eatingForbidden : Bool) : Bool := eatingForbidden

theorem textualCase  :
    ((words.drop 0).take 6 = ["דהא", "איתקש", "השבתת", "שאור", "לאכילת", "חמץ"]) ∧
    (removalTime3181 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ואכילת", "חמץ", "לאכילת", "מצה"]) ∧
    (removalTime3181 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemovalJuxtaposedWithEating
