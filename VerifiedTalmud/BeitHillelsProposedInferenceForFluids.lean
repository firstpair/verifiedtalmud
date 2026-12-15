import VerifiedTalmud.Catalog
/-! 34b:9. Assume Beit Hillel’s proposed inference from the less restricted case to the more restricted one for the fluids under discussion. A logical counterexample tests the direction alone, without asserting a contrary ruling. -/
namespace Talmud.BeitHillelsProposedInferenceForFluids
open Catalog

def words : List String := ["וב\"ה", "לכתוב", "רחמנא", "בנקבה", "ולא", "בעי", "זכר", "ואנא", "אמינא", "ומה", "נקבה", "שאינה", "טעונה", "פריעה", "ופרימה", "ואינה", "אסורה", "בתשמיש", "המטה", "רבי", "רחמנא", "מעינותיה", "זכר", "לא", "כ\"ש"]

abbrev transfer (female male : Prop) := female → male

theorem textualCase (f m : Prop) (explicitCase : f) (rule : transfer f m) :
    ((words.drop 1).take 6 = ["לכתוב", "רחמנא", "בנקבה", "ולא", "בעי", "זכר"]) ∧
    (f ∧ m) := by
  refine ⟨by decide, ?_⟩
  exact ⟨explicitCase, rule explicitCase⟩

theorem consequence  :
    ((words.drop 19).take 6 = ["רבי", "רחמנא", "מעינותיה", "זכר", "לא", "כ\"ש"]) ∧
    (transfer False True ∧ ¬ transfer True False) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeitHillelsProposedInferenceForFluids
