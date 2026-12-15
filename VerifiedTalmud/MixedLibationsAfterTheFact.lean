import VerifiedTalmud.Catalog
/-! 89b:6–7. Rabbi Yoḥanan says the mishna speaks only of libations that became mixed, not of mixing them ab initio. The flags mark mixing ab initio and the same oil-to-flour ratio. If each was mixed with its oil separately and they then became mixed, they are valid. The flags mark separate mixing first and a different ratio. -/
namespace Talmud.MixedLibationsAfterTheFact
open Catalog

def paragraph6 : List String := ["אמר", "ר'", "יוחנן", "אם", "נתערבו", "קא", "אמר"]
def paragraph7 : List String := ["אי", "הכי", "ואין", "מערבין", "נסכי", "כבשים", "בנסכי", "פרים", "ואילים", "ואפילו", "נתערבו", "נמי", "לא", "והא", "מדקתני", "סיפא", "בללן", "אלו", "בפני", "עצמן", "ואלו", "בפני", "עצמן", "ונתערבו", "כשרין", "מכלל", "דרישא", "לכתחלה", "קא", "אמר"]

def words : List String := paragraph6 ++ paragraph7
abbrev mixingPermitted (abInitio sameRatio : Bool) : Bool := sameRatio && !abInitio
abbrev validMix (eachMixedFirst differentRatio : Bool) : Bool := eachMixedFirst || !differentRatio

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["אם", "נתערבו", "קא", "אמר"]) ∧
    (mixingPermitted true true = false ∧ mixingPermitted false true = true ∧ mixingPermitted a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 9 = ["בללן", "אלו", "בפני", "עצמן", "ואלו", "בפני", "עצמן", "ונתערבו", "כשרין"]) ∧
    (validMix true true = true ∧ validMix false true = false ∧ validMix e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MixedLibationsAfterTheFact
