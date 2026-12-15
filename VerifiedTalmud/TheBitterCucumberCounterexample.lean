import VerifiedTalmud.Catalog
/-! 143a:4–5. Hold the outer portion eligible. The proposed analogy requires an ineligible second component. The reply counts the inner portion as valid teruma at that level. The model leaves any supplemental separation obligation distinct. -/
namespace Talmud.TheBitterCucumberCounterexample
open Catalog

def paragraph4 : List String := ["אמאי", "את", "וחמור", "הוא"]
def paragraph5 : List String := ["שאני", "התם", "דמדאורייתא", "תרומה", "מעלייתא", "היא"]

def words : List String := paragraph4 ++ paragraph5
abbrev mixed (outer inner : Bool) := outer != inner
abbrev validPart (biblical bitter : Bool) := biblical || !bitter

theorem textualCase (i : Bool) :
    ((words.drop 0).take 4 = ["אמאי", "את", "וחמור", "הוא"]) ∧
    (mixed true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b : Bool) :
    ((words.drop 4).take 6 = ["שאני", "התם", "דמדאורייתא", "תרומה", "מעלייתא", "היא"]) ∧
    (mixed (validPart true false) (validPart true b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheBitterCucumberCounterexample
