import VerifiedTalmud.Catalog
/-! 57b:4. Formalize Abaye’s inference as a premise. The question concerns whether a dispute must be inferred. Distinguish assuming no disagreement from merely lacking a recorded dissent. -/
namespace Talmud.AbayeInfersADispute
open Catalog

def words : List String := ["א\"ל", "אביי", "הלכה", "מכלל", "דפליגי"]

abbrev inference (ruling dispute : Bool) := ruling = true → dispute = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 3 = ["הלכה", "מכלל", "דפליגי"]) ∧
    (inference true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 2 = ["מכלל", "דפליגי"]) ∧
    (inference r false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AbayeInfersADispute
