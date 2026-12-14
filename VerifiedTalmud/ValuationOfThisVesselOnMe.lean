import VerifiedTalmud.Catalog
/-! 14b:14. Rav Giddel says in Rav’s name: one who says, the valuation of this vessel is on me. The second flag marks the principle, given in the sequel, that a person does not speak in vain; it is not quoted here. Fixed valuations apply only to persons, so the Mishnah must mean a vow of a vessel’s worth; without that reading the vow would be void. -/
namespace Talmud.ValuationOfThisVesselOnMe
open Catalog

def words : List String := ["הערכין", "כו':", "מאי", "ערכין", "המטלטלין", "א\"ר", "גידל", "אמר", "רב", "באומר", "ערך", "כלי", "זה", "עלי", "דא\"ר", "גידל", "אמר", "רב"]

abbrev obligated (valuationOfVessel wordsNotInVain : Bool) := valuationOfVessel && wordsNotInVain

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 6).take 1 = ["גידל"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["רב", "באומר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["באומר", "ערך", "כלי", "זה", "עלי"]) ∧
    (obligated true true = true ∧ obligated false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["מאי", "ערכין", "המטלטלין"]) ∧
    (obligated v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.ValuationOfThisVesselOnMe
