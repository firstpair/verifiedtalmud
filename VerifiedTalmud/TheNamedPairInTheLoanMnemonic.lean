import VerifiedTalmud.Catalog
/-! 41b:8. These are illustrative witnesses. In the incident introduced by this cue, Abaye accepts two substitutes while Rava insists on the specified pair. The fields test number alone and number together with identity for the repayment in the first incident. -/
namespace Talmud.TheNamedPairInTheLoanMnemonic
open Catalog

def words : List String := ["סימן", "ראוב\"ן", "ושמעו\"ן", "דתנ\"ו", "הלכת\"א", "יזפ\"י", "ופר\"ע", "פלוני", "ופלוני", "עפצ\"י", "סטרא\"י", "בהימנות\"א", "כבי", "תרי:"]

abbrev repayment204 (two named : Bool) := (two, two && named)

theorem textualCase  :
    ((words.drop 0).take 3 = ["סימן", "ראוב\"ן", "ושמעו\"ן"]) ∧
    (repayment204 true false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t n : Bool) :
    ((words.drop 5).take 4 = ["יזפ\"י", "ופר\"ע", "פלוני", "ופלוני"]) ∧
    ((repayment204 t n).1 ≠ (repayment204 t n).2 ↔ t = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

end Talmud.TheNamedPairInTheLoanMnemonic
