import VerifiedTalmud.Catalog
/-! 76b:12. The test concerns a claim of prior ignorance. A visible condition falls outside the hidden category regardless of the second input. Read with 77a.1. In the example as classified there, predictable intervals make concealment possible. Prior knowledge would still defeat this particular claim. -/
namespace Talmud.NachmanAndTheHiddenBlemishQualification
open Catalog

def words : List String := ["וחכמים", "אומרים", "בד\"א", "במומין", "שבסתר:", "אמר", "רב", "נחמן"]

abbrev claim126 (concealable previouslyKnown : Bool) := concealable && !previouslyKnown

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["וחכמים", "אומרים", "בד\"א", "במומין", "שבסתר:"]) ∧
    (claim126 false k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (r k : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 3 = ["אמר", "רב", "נחמן"]) ∧
    (claim126 r k = true ↔ r = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases k <;> decide

end Talmud.NachmanAndTheHiddenBlemishQualification
