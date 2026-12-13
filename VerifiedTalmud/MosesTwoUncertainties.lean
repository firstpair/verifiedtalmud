import VerifiedTalmud.Catalog
/-! 78b:4. Compare only the forms of uncertainty in the objection to deriving a rule from the wood gatherer. -/
namespace Talmud.MosesTwoUncertainties
open Catalog

def words : List String := ["ורבנן", "נמי", "לילפי", "ממקושש", "מקושש", "בר", "קטלא", "הוא", "ומשה", "לא", "הוה", "ידע", "קטליה", "במאי", "לאפוקי", "האי", "דלא", "ידעינן", "אי", "בר", "קטלא", "הוא", "אי", "לאו", "בר", "קטלא", "הוא"]

def named (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["ומשה"]) else
  false
def applicable (liabilityKnown formKnown : Bool) := liabilityKnown && !formKnown

theorem separate (f : Bool) :
    named «moses» = true ∧
    (words.drop 4).take 4 = ["מקושש", "בר", "קטלא", "הוא"] ∧
    (words.drop 14).take 4 = ["לאפוקי", "האי", "דלא", "ידעינן"] ∧
    (applicable false f = false) := by
  cases f <;> decide

theorem distinction (l f : Bool) :
    named «moses» = true ∧
    (words.drop 8).take 6 = ["ומשה", "לא", "הוה", "ידע", "קטליה", "במאי"] ∧
    (applicable l f = true ↔ l = true ∧ f = false) := by
  cases l <;> cases f <;> decide

end Talmud.MosesTwoUncertainties
