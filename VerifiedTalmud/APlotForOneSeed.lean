import VerifiedTalmud.Catalog
/-! 103a:5. Measure capacity in planting places. One place suffices for the pumpkin seed in the example. A single dye plant supplies the parallel. This counts planting places without equating physical dimensions. -/
namespace Talmud.APlotForOneSeed
open Catalog

def words : List String := ["גמ׳", "למאי", "חזי", "חזי", "לביזרא", "דקרא", "דכוותה", "גבי", "משכן", "שכן", "ראוי", "לקלח", "אחד", "של", "סמנין:"]

abbrev usable474 (places : Nat) := 1 ≤ places

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["למאי", "חזי", "חזי", "לביזרא", "דקרא"]) ∧
    (usable474 n ↔ n ≠ 0) := by
  refine ⟨by decide, ?_⟩
  unfold usable474
  omega

theorem consequence  :
    ((words.drop 6).take 9 = ["דכוותה", "גבי", "משכן", "שכן", "ראוי", "לקלח", "אחד", "של", "סמנין:"]) ∧
    (usable474 1 ∧ ¬ usable474 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.APlotForOneSeed
