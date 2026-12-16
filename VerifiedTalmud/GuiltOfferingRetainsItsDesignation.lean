import VerifiedTalmud.Catalog
/-! 25b:5. Akiva cites the guilt offering designation and immediately glosses it as remaining in its state. The inherited rule supplies grazing for the corresponding guilt offering whenever the sin offering would die. Only this direction is claimed. -/
namespace Talmud.GuiltOfferingRetainsItsDesignation
open Catalog

def words : List String := ["ר\"ע", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "אשם", "הוא", "בהוייתו", "יהא:", "למה", "לי", "קרא", "גמרא", "גמירין", "לה", "כל", "שבחטאת", "מתה", "באשם", "רועה"]

abbrev graze130 (sinDies : Bool) := sinDies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ר\"ע", "אומר", "אינו", "צריך"] ∧
     (words.drop 7).take 4 = ["אשם", "הוא", "בהוייתו", "יהא:"]) ∧
    ((words.drop 7).take 2 = ["אשם","הוא"] ∧ (words.drop 9).take 2 = ["בהוייתו","יהא:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 3 = ["למה", "לי", "קרא"] ∧
     (words.drop 17).take 5 = ["כל", "שבחטאת", "מתה", "באשם", "רועה"]) ∧
    (d = true → graze130 d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GuiltOfferingRetainsItsDesignation
