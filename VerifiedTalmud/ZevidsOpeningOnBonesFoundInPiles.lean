import VerifiedTalmud.Catalog
/-! 83a:14. The question about the circumstances ends in an introductory such as. The example continues on 83b. In 83b.1 Zevid considers a pile with visible examples of removed marrow. The inference that all were emptied depends on the absence of a restriction on breaking these bones. -/
namespace Talmud.ZevidsOpeningOnBonesFoundInPiles
open Catalog

def words : List String := ["רב", "זביד", "אמר", "הכא", "במאי", "עסקינן", "כגון"]

abbrev presumption123 (pile opened unrestricted : Bool) := pile && opened && unrestricted

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 7 = ["רב", "זביד", "אמר", "הכא", "במאי", "עסקינן", "כגון"]) ∧
    (words.drop 3 = ["הכא","במאי","עסקינן","כגון"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 3).take 4 = ["הכא", "במאי", "עסקינן", "כגון"]) ∧
    (presumption123 true true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ZevidsOpeningOnBonesFoundInPiles
