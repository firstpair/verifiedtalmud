import VerifiedTalmud.Catalog
/-! 65b:1. The baraita excludes the witnesses for lack of an act. Compare a rule that treats everything beyond thought as an act. Fix the stated no-act classification. Test whether the testimony is confined to thought, leaving the reply open. -/
namespace Talmud.ZeirasChallengeFromConspiringWitnesses
open Catalog

def words : List String := ["מתיב", "ר'", "זירא", "יצאו", "עדים", "זוממין", "שאין", "בהן", "מעשה", "ואמאי", "הא", "ליתנהו", "בלב"]

abbrev proposed (mentalOnly : Bool) := !mentalOnly
abbrev conflicts (mentalOnly classifiedAct : Bool) := proposed mentalOnly ≠ classifiedAct

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 2 = ["ר'", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 9 = ["מתיב", "ר'", "זירא", "יצאו", "עדים", "זוממין", "שאין", "בהן", "מעשה"]) ∧
    (conflicts false false ∧ ¬ conflicts true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 4 = ["ואמאי", "הא", "ליתנהו", "בלב"]) ∧
    (conflicts m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ZeirasChallengeFromConspiringWitnesses
