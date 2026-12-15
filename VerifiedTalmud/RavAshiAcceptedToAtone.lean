import VerifiedTalmud.Catalog
/-! 4b:7. Rav Ashi derives it from “and it shall be accepted for him to atone”: it atones for him only when offered for him. The flags mark slaughter for its owner and otherwise proper service. The first flag false marks slaughter for another owner; the second is the rest of the service. -/
namespace Talmud.RavAshiAcceptedToAtone
open Catalog

def words : List String := ["רב", "אשי", "מונרצה", "לו", "לכפר", "קאמר:"]

abbrev atones (forOwner proper : Bool) : Bool := forOwner && proper

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["רב", "אשי", "מונרצה", "לו", "לכפר"]) ∧
    (atones true true = true ∧ atones false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 2 = ["לו", "לכפר"]) ∧
    (atones false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavAshiAcceptedToAtone
