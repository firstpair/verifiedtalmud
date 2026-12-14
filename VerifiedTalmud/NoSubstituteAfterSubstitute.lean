import VerifiedTalmud.Catalog
/-! 9a:9–10. Lashes, and the prohibition of sale and redemption. Only the animal exchanged at the outset is a substitute; the second flag marks an animal that is already an offering. -/
namespace Talmud.NoSubstituteAfterSubstitute
open Catalog

def paragraph9 : List String := ["ואימא", "שחטיה", "לשם", "תמורה", "ליהוי", "תמורה", "למאי", "הילכתא", "למלקא", "עליה", "אי", "נמי", "למיקם", "עליה", "(ויקרא", "כז,", "כח)", "בלא", "ימכר", "ולא", "יגאל"]
def paragraph10 : List String := ["אמר", "מר", "זוטרא", "בריה", "דרב", "נחמן", "אמר", "קרא", "(ויקרא", "כז,", "י)", "והיה", "הוא", "ותמורתו", "זו", "תמורה", "ואין", "אחר", "תמורה"]

def words : List String := paragraph9 ++ paragraph10
abbrev becomesSubstitute (declared alreadyOffering : Bool) := declared && !alreadyOffering

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 22).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  false

theorem textualCase (lashes redemption : Nat) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 8).take 2 = ["למלקא", "עליה"] ∧
     (words.drop 17).take 4 = ["בלא", "ימכר", "ולא", "יגאל"]) ∧
    (lashes = 1 → redemption = 1 → lashes + redemption = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     (words.drop 35).take 5 = ["זו", "תמורה", "ואין", "אחר", "תמורה"]) ∧
    (becomesSubstitute d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoSubstituteAfterSubstitute
