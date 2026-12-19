import VerifiedTalmud.Catalog
/-! 14b:3. Asked. Unfit and impure. -/
namespace Talmud.UnfitAndImpure
open Catalog

def words : List String := ["ומאי", "הוסיף", "דאילו", "התם", "טמא", "וטמא", "ואילו", "הכא", "פסול", "וטמא"]

abbrev added5584 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומאי", "הוסיף"]) ∧
    (added5584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["ואילו", "הכא", "פסול", "וטמא"]) ∧
    (added5584 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnfitAndImpure
