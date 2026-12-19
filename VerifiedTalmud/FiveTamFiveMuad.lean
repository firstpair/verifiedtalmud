import VerifiedTalmud.Catalog
/-! 15b:19. Five. Five. -/
namespace Talmud.FiveTamFiveMuad
open Catalog

def words : List String := ["מתני׳", "חמשה", "תמין", "וחמשה", "מועדין"]

abbrev kinds3480 : Nat × Nat := (5, 5)

theorem textualCase  :
    ((words.drop 0).take 3 = ["מתני׳", "חמשה", "תמין"]) ∧
    (kinds3480.1 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["וחמשה", "מועדין"]) ∧
    (kinds3480.2 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveTamFiveMuad
