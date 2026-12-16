import VerifiedTalmud.Catalog
/-! 23a:1. Rav Huna’s statement begins on 22b. For the writers discussed there, the exception requires an adult supervising the act. The adult present instructs the writer to write for the specific woman. Hold the other requirements for the document fixed. -/
namespace Talmud.SupervisingTheWritingForHerSake
open Catalog

def words : List String := ["והוא", "שהיה", "גדול", "עומד", "על", "גביו"]

abbrev supervised607 (adult watching directs : Bool) := adult && watching && directs

theorem textualCase (a d : Bool) :
    ((words.drop 0).take 6 = ["והוא", "שהיה", "גדול", "עומד", "על", "גביו"]) ∧
    (supervised607 a false d = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 0).take 6 = ["והוא", "שהיה", "גדול", "עומד", "על", "גביו"]) ∧
    (supervised607 true true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SupervisingTheWritingForHerSake
