import VerifiedTalmud.Catalog
/-! 24b:1. The answer to the question on 24a concerns avoiding a quarrel over the minor’s role. Either the father or teacher could object. The teacher supplies an independent reason exactly when the father would not object and the teacher would. -/
namespace Talmud.TheTwoPossibleDisputantsForAMinor
open Catalog

def words : List String := ["הכא", "נמי", "איכא", "נצויי", "אביו", "ונצויי", "רבו:"]

abbrev concern177 (father teacher : Bool) := father || teacher

theorem textualCase (f t : Bool) :
    ((words.drop 0).take 7 = ["הכא", "נמי", "איכא", "נצויי", "אביו", "ונצויי", "רבו:"]) ∧
    (concern177 f t = true ↔ f = true ∨ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

theorem consequence (f t : Bool) :
    ((words.drop 3).take 4 = ["נצויי", "אביו", "ונצויי", "רבו:"]) ∧
    (concern177 f t ≠ f ↔ f = false ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases t <;> decide

end Talmud.TheTwoPossibleDisputantsForAMinor
