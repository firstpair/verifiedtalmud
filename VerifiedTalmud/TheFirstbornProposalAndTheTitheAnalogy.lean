import VerifiedTalmud.Catalog
/-! 9a:7–8. The pair records requiring libations and giving the animal to the priests. Compare the suggested firstborn treatment with ordinary peace offering treatment. The exclusion of a substitute tithe in 9a:6 is carried over to the firstborn. Hold the proposed intent fixed and vary acceptance of that inference. -/
namespace Talmud.TheFirstbornProposalAndTheTitheAnalogy
open Catalog

def paragraph7 : List String := ["אימא", "שחטיה", "לשם", "בכור", "ליהוי", "כבכור", "למאי", "הילכתא", "דלא", "ליבעי", "נסכים", "אי", "נמי", "דליתביה", "לכהנים"]
def paragraph8 : List String := ["בכור", "נמי", "עברה", "עברה", "ממעשר", "גמר"]

def words : List String := paragraph7 ++ paragraph8
abbrev effects1546 (firstborn : Bool) := (!firstborn, firstborn)
abbrev transfer1546 (intent analogy : Bool) := intent && !analogy

theorem textualCase (f : Bool) :
    ((words.drop 2).take 4 = ["לשם", "בכור", "ליהוי", "כבכור"] ∧
     (words.drop 8).take 7 = ["דלא", "ליבעי", "נסכים", "אי", "נמי", "דליתביה", "לכהנים"]) ∧
    (effects1546 f = (false,true) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 6 = ["בכור", "נמי", "עברה", "עברה", "ממעשר", "גמר"]) ∧
    (effects1546 (transfer1546 true a) = (true,false) ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheFirstbornProposalAndTheTitheAnalogy
