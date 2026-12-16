import VerifiedTalmud.Catalog
/-! 52a:1. The answer spans the page boundary. Fragrance requires a blessing before enjoyment but none afterward, unlike the reported western practice for phylacteries. The additional example preserves the asymmetry even where a closing blessing is said on removal of phylacteries. -/
namespace Talmud.TheBlessingOverFragrantSpices
open Catalog

def words : List String := ["ריחני"]

abbrev beforeOnly764 (prior after : Bool) := prior && !after

theorem textualCase  :
    ((words.drop 0).take 1 = ["ריחני"]) ∧
    (beforeOnly764 true false = true ∧ beforeOnly764 true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 0).take 1 = ["ריחני"]) ∧
    (beforeOnly764 true a ≠ beforeOnly764 true b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheBlessingOverFragrantSpices
