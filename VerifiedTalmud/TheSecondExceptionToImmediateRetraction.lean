import VerifiedTalmud.Catalog
/-! Restrict this model to the stated time rule and its two exceptions. With betrothal set aside, accepting an idol blocks retraction even inside the interval. The opening word of 130a adds betrothal to the exceptions on 129b. Compare the completed rule with the first exception alone. -/
namespace Talmud.TheSecondExceptionToImmediateRetraction
open Catalog

def earlier : List String := ["והלכתא", "כל", "תוך", "כדי", "דבור", "כדבור", "דמי", "לבר", "מעבודת", "כוכבים"]
def later : List String := ["וקדושין:"]

abbrev retract2120 (timely idol betrothal : Bool) := timely && !idol && !betrothal

theorem textualCase (t i : Bool) :
    (earlier.drop 7 = ["לבר","מעבודת","כוכבים"]) ∧
    (retract2120 t i false ≠ t ↔ t = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> decide

theorem consequence (t i b : Bool) :
    (earlier.drop 7 ++ later = ["לבר","מעבודת","כוכבים","וקדושין:"]) ∧
    (retract2120 t i b ≠ retract2120 t i false ↔ t = true ∧ i = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases i <;> cases b <;> decide

end Talmud.TheSecondExceptionToImmediateRetraction
