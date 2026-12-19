import VerifiedTalmud.Catalog
/-! 25a:1. Positive and negative. No. -/
namespace Talmud.PositiveNotOverridingBoth
open Catalog

def words : List String := ["עשה", "והוה", "ליה", "יום", "טוב", "עשה", "ולא", "תעשה", "ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]

abbrev overrides5376 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 7 = ["והוה", "ליה", "יום", "טוב", "עשה", "ולא", "תעשה"]) ∧
    (overrides5376 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["ואין", "עשה", "דוחה", "את", "לא", "תעשה", "ועשה"]) ∧
    (overrides5376 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PositiveNotOverridingBoth
