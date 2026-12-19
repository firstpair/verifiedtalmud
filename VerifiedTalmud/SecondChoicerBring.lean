import VerifiedTalmud.Catalog
/-! 64b:1. Choicer. Yes. -/
namespace Talmud.SecondChoicerBring
open Catalog

def words : List String := ["ואם", "היה", "השני", "מובחר", "ממנו", "יביאנו"]

abbrev bring5641 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואם", "היה", "השני", "מובחר", "ממנו"]) ∧
    (bring5641 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 1 = ["יביאנו"]) ∧
    (bring5641 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondChoicerBring
