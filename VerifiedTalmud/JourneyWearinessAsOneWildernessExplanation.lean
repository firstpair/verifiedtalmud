import VerifiedTalmud.Catalog
/-! 71b:19. The aligned discussion returns to Joshua’s account. Treat the proposed weariness and any alternative as independently sufficient explanations in the discussion. The introductory formula offers one possibility. Only excluding other possibilities forces this one within the model. -/
namespace Talmud.JourneyWearinessAsOneWildernessExplanation
open Catalog

def words : List String := ["ובמדבר", "מאי", "טעמא", "לא", "מהול", "איבעית", "אימא", "משום", "חולשא", "דאורחא"]

abbrev accounts1607 (weary other : Bool) := weary || other
def inPassage (p : Person) : Bool := [«joshua»].contains p

theorem textualCase (o : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 0).take 10 = ["ובמדבר", "מאי", "טעמא", "לא", "מהול", "איבעית", "אימא", "משום", "חולשא", "דאורחא"]) ∧
    (accounts1607 true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «joshua» = true ∧
     (words.drop 5).take 5 = ["איבעית", "אימא", "משום", "חולשא", "דאורחא"]) ∧
    ((∀ w : Bool, accounts1607 w o = true → w = true) ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.JourneyWearinessAsOneWildernessExplanation
