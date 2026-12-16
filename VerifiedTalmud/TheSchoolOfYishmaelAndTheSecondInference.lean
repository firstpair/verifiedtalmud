import VerifiedTalmud.Catalog
/-! 50a:1. The sentence starts on 49b. The school of Rabbi Yishmael supplies precedent for an a fortiori inference from a law learned by juxtaposition. Assume the other premises hold. The two routes compared across the page boundary have different outcomes in this discussion of sacred matters. -/
namespace Talmud.TheSchoolOfYishmaelAndTheSecondInference
open Catalog

def words : List String := ["מדתנא", "דבי", "ר'", "ישמעאל"]

abbrev transmit254 (fortiori premise : Bool) := fortiori && premise

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["מדתנא", "דבי", "ר'", "ישמעאל"]) ∧
    (transmit254 true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["מדתנא", "דבי", "ר'", "ישמעאל"]) ∧
    (transmit254 true true = true ∧ transmit254 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSchoolOfYishmaelAndTheSecondInference
