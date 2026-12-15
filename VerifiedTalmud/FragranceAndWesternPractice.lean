import VerifiedTalmud.Catalog
/-! 44b:6–7. Compare only removing tefillin and smelling fragrance under the reported practice. The comparison practice omits the blessing upon removal. Both omit a concluding blessing for fragrance. -/
namespace Talmud.FragranceAndWesternPractice
open Catalog

def paragraph6 : List String := ["ולבני", "מערבא", "דבתר", "דמסלקי", "תפילייהו", "מברכי", "אקב\"ו", "לשמור", "חקיו", "לאפוקי", "מאי"]
def paragraph7 : List String := ["לאפוקי", "ריחני"]

def words : List String := paragraph6 ++ paragraph7
inductive Act where | removal | fragrance deriving DecidableEq
abbrev afterBlessing (western : Bool) (a : Act) := western = true ∧ a = .removal

theorem textualCase (a : Act) :
    ((words.drop 2).take 4 = ["דבתר", "דמסלקי", "תפילייהו", "מברכי"]) ∧
    (afterBlessing true a ↔ a = .removal) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Act) :
    ((words.drop 11).take 2 = ["לאפוקי", "ריחני"]) ∧
    ((¬ afterBlessing true a ∧ ¬ afterBlessing false a) ↔ a = .fragrance) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FragranceAndWesternPractice
