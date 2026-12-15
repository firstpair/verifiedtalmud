import VerifiedTalmud.Catalog
/-! 42a:15. Rabbi Akiva (written ר"ע, the project convention) reads “the owner of the ox shall be clear” as clearing him of the payment for a slave. The first flag marks a forewarned ox, the second a slave killed by it; the owner of an innocuous ox that killed a slave is clear, the owner of a forewarned one is not. The clearing applies to the innocuous ox the verse speaks of; whatever the victim, the owner of a forewarned ox is not cleared by it. -/
namespace Talmud.OwnerClearOfTheSlavesPrice
open Catalog

def words : List String := ["תניא", "אידך", "בעל", "השור", "נקי", "ר\"ע", "אומר", "נקי", "מדמי", "עבד"]

abbrev ownerClear (forewarned slaveKilled : Bool) : Bool := slaveKilled && !forewarned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 3 = ["נקי", "מדמי", "עבד"]) ∧
    (ownerClear false true = true ∧ ownerClear true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 3 = ["בעל", "השור", "נקי"]) ∧
    (ownerClear true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.OwnerClearOfTheSlavesPrice
