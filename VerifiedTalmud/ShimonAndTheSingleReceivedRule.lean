import VerifiedTalmud.Catalog
/-! 6b:9. Model Shimon’s answer by requiring every category to be possible for this owner. Compare separate application to the category under consideration. The aligned explanation treats the tradition for sin offerings left to die as indivisible. -/
namespace Talmud.ShimonAndTheSingleReceivedRule
open Catalog

def words : List String := ["וכי", "דנין", "אפשר", "משאי", "אפש'", "ר\"ש", "בחד", "מקום", "גמיר:"]

abbrev teacher := «shimon-bar-yochai»
abbrev included (possible othersPossible unified : Bool) := possible && (!unified || othersPossible)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (p o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["וכי", "דנין", "אפשר", "משאי", "אפש'"] ∧
     (words.drop 5).take 4 = ["ר\"ש", "בחד", "מקום", "גמיר:"]) ∧
    (teacher = «shimon-bar-yochai» ∧ (included p o true ≠ included p o false ↔ p = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["ר\"ש", "בחד", "מקום", "גמיר:"]) ∧
    (included p false true = false ∧ included p true true = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShimonAndTheSingleReceivedRule
