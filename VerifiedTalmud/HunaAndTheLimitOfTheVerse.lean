import VerifiedTalmud.Catalog
/-! 113b:7. In these two cases, testing an unauthorized taking against a finding reveals the difference exactly outside the exceptional setting of the verse. The model tracks this prohibition alone. Removing the restriction on the scriptural exception would change the classification of both acts only if both were takings. The argument about the verse cannot by itself extend this prohibition to finding. -/
namespace Talmud.HunaAndTheLimitOfTheVerse
open Catalog

def words : List String := ["אמר", "רב", "ביבי", "בר", "גידל", "אמר", "ר\"ש", "חסידא", "גזל", "כנעני", "אסור", "אבידתו", "מותרת", "גזילו", "אסור", "דאמר", "רב", "הונא", "מנין", "לגזל", "הכנעני", "שהוא", "אסור", "שנאמר", "(דברים", "ז,", "טז)", "ואכלת", "את", "כל", "העמים", "אשר", "ה'", "אלהיך", "נותן", "לך", "בזמן", "שהן", "מסורים", "בידך", "ולא", "בזמן", "שאינם", "מסורין", "בידך"]

def barred (taking delivered : Bool) := taking && !delivered

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 16).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (delivered : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 8).take 5 = ["גזל", "כנעני", "אסור", "אבידתו", "מותרת"]) ∧
    (barred true delivered ≠ barred false delivered ↔ delivered = false) := by
  refine ⟨by decide, ?_⟩
  cases delivered <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 36).take 9 = ["בזמן", "שהן", "מסורים", "בידך", "ולא", "בזמן", "שאינם", "מסורין", "בידך"]) ∧
    ((barred a false ≠ barred a true ∧ barred b false ≠ barred b true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HunaAndTheLimitOfTheVerse
