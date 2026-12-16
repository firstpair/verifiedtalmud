import VerifiedTalmud.Catalog
/-! 45b:14. Rav Naḥman bar Yitzḥak explains on 46a that witnesses to hiring enable the worker’s oath. Establishing hiring alone does not establish an unpaid wage. The second field marks proof compelling payment. The first marks evidence of hiring, which the first clause presupposes. -/
namespace Talmud.ProofThatEnablesTheWorkersOath
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "בר", "יצחק"]

abbrev proof205 (hired due : Bool) := (hired, due)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    (proof205 true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) ∧
    ((proof205 h d).2 = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.ProofThatEnablesTheWorkersOath
