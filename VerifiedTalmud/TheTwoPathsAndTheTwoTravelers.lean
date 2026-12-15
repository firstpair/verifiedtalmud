import VerifiedTalmud.Catalog
/-! 27a:14. The pair lists the status of each route in travel order. The later adjudication is outside this comparison. Both possible assignments contain exactly one impure path. -/
namespace Talmud.TheTwoPathsAndTheTwoTravelers
open Catalog

def words : List String := ["ומאי", "שנא", "משני", "שבילין", "אחד", "טמא", "ואחד", "טהור", "והלך", "באחד", "מהן", "ועשה", "טהרות", "ובא", "חבירו", "והלך", "בשני", "ועשה", "טהרות"]

abbrev paths58 (firstImpure : Bool) := (firstImpure,!firstImpure)
abbrev one58 (p : Bool × Bool) := p.1 ≠ p.2

theorem textualCase (a : Bool) :
    ((words.drop 2).take 6 = ["משני", "שבילין", "אחד", "טמא", "ואחד", "טהור"]) ∧
    (one58 (paths58 a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 8).take 11 = ["והלך", "באחד", "מהן", "ועשה", "טהרות", "ובא", "חבירו", "והלך", "בשני", "ועשה", "טהרות"]) ∧
    ((paths58 a).swap = paths58 (!a) ∧ paths58 a ≠ paths58 (!a)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheTwoPathsAndTheTwoTravelers
