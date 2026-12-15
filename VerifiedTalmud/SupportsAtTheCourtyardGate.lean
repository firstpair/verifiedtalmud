import VerifiedTalmud.Catalog
/-! 66b:2. The supports and chair supply a counterexample to that implication. Record the two prohibitions separately without assuming the same rationale. -/
namespace Talmud.SupportsAtTheCourtyardGate
open Catalog

def words : List String := ["טמאין", "מדרס", "ואין", "יוצאין", "בהן", "בשבת", "ואין", "נכנסין", "בהן", "לעזרה:"]

structure Ruling where
  midras : Bool
  street : Bool
  courtyard : Bool
abbrev supports : Ruling := ⟨true,false,false⟩

theorem textualCase  :
    ((words.drop 0).take 2 = ["טמאין", "מדרס"] ∧
     (words.drop 2).take 4 = ["ואין", "יוצאין", "בהן", "בשבת"]) ∧
    (supports.midras = true ∧ supports.street = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 8 = ["ואין", "יוצאין", "בהן", "בשבת", "ואין", "נכנסין", "בהן", "לעזרה:"]) ∧
    (supports.street = supports.courtyard ∧ supports.courtyard = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SupportsAtTheCourtyardGate
