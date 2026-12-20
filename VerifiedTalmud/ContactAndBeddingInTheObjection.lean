import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33a:14. In Yaakov’s objection record just the stringent or lenient outcome for each route of transmission. Simultaneously reversing both results preserves agreement. Fix the result for touch and require that the two routes agree. This determines the bedding result uniquely within the proposed comparison. -/
namespace Talmud.ContactAndBeddingInTheObjection
open Catalog

def words : List String := ["מתקיף", "לה", "רבי", "יעקב", "אימא", "כהיא", "מה", "היא", "לא", "חלקת", "בה", "בין", "מגעה", "למשכבה", "לטמא", "אדם", "ולטמא", "בגדים", "לחומרא", "אף", "הוא", "לא", "תחלוק", "בו", "בין", "מגעו", "למשכבו", "לטמא", "אדם", "ולטמא", "בגדים", "לקולא"]


def equalTreatment (touch bedding : Bool) := touch == bedding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-contact-niddah» then decide ((words.drop 2).take 2 = ["רבי", "יעקב"]) else
  false

theorem samePatternOppositeResult (t b : Bool) :
    (inPassage «rabbi-yaakov-contact-niddah» = true ∧
     (words.drop 6).take 8 = ["מה", "היא", "לא", "חלקת", "בה", "בין", "מגעה", "למשכבה"] ∧
     (words.drop 18).take 9 = ["לחומרא", "אף", "הוא", "לא", "תחלוק", "בו", "בין", "מגעו", "למשכבו"] ∧
     (words.drop 31).take 1 = ["לקולא"]) ∧
    (equalTreatment t b = equalTreatment (!t) (!b) ∧ (t,b) ≠ (!t,!b)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

theorem oneFurtherPremise (t a b : Bool) :
    (inPassage «rabbi-yaakov-contact-niddah» = true ∧
     (words.drop 14).take 5 = ["לטמא", "אדם", "ולטמא", "בגדים", "לחומרא"] ∧
     (words.drop 27).take 5 = ["לטמא", "אדם", "ולטמא", "בגדים", "לקולא"]) ∧
    (equalTreatment t a = true → equalTreatment t b = true → a = b) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> cases b <;> decide

end Talmud.ContactAndBeddingInTheObjection
