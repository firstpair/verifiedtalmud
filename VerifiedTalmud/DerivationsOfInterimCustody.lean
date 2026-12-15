import VerifiedTalmud.Catalog
/-! 78b:2–3. Treat each cited derivation as available. Test support for custody alone. Keep the wood gatherer precedent and test the two stated arguments only. -/
namespace Talmud.DerivationsOfInterimCustody
open Catalog

def paragraph2 : List String := ["ורבנן", "האי", "ונקה", "המכה", "מאי", "דרשי", "ביה", "מלמד", "שחובשין", "אותו"]
def paragraph3 : List String := ["ורבי", "נחמיה", "חבישה", "מנא", "ליה", "יליף", "ממקושש"]

def words : List String := paragraph2 ++ paragraph3
abbrev basis (nehemya acquittal gatherer : Bool) := if nehemya then gatherer else acquittal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 10).take 2 = ["ורבי", "נחמיה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 2).take 8 = ["ונקה", "המכה", "מאי", "דרשי", "ביה", "מלמד", "שחובשין", "אותו"] ∧
     (words.drop 10).take 7 = ["ורבי", "נחמיה", "חבישה", "מנא", "ליה", "יליף", "ממקושש"]) ∧
    (basis n true true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 7 = ["ורבי", "נחמיה", "חבישה", "מנא", "ליה", "יליף", "ממקושש"]) ∧
    (basis n false true = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.DerivationsOfInterimCustody
