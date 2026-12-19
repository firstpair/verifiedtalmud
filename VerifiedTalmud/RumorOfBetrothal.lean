import VerifiedTalmud.Catalog
/-! 89a:20. Spread about her. That she was betrothed. -/
namespace Talmud.RumorOfBetrothal
open Catalog

def words : List String := ["ההיא", "דנפק", "עלה", "קלא", "דאיקדשה"]

abbrev rumor3644 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ההיא", "דנפק", "עלה", "קלא"]) ∧
    (rumor3644 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 1 = ["דאיקדשה"]) ∧
    (rumor3644 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RumorOfBetrothal
