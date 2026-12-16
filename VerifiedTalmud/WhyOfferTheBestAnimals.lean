import VerifiedTalmud.Catalog
/-! 24b:3. The first field marks the particular attraction to buyers ascribed to the best stock. The attraction is compatible with selling at the stated valuation. -/
namespace Talmud.WhyOfferTheBestAnimals
open Catalog

def words : List String := ["ומ\"ש", "מיטב", "כי", "היכי", "דליקפץ", "עליהן", "זבינא"]

abbrev sale373 (best : Bool) (price : Nat) := (best, price)

theorem textualCase (p : Nat) :
    ((words.drop 0).take 2 = ["ומ\"ש", "מיטב"]) ∧
    ((sale373 true p).1 ≠ (sale373 false p).1) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (p : Nat) :
    ((words.drop 2).take 5 = ["כי", "היכי", "דליקפץ", "עליהן", "זבינא"]) ∧
    ((sale373 true p).2 = p) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.WhyOfferTheBestAnimals
