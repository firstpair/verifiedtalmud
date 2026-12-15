import VerifiedTalmud.Catalog
/-! 22b:7–9. Track the additional textual basis for the hide separately from the scope of the eating clause. Compare availability of the owner clause with its use for other interpretations. -/
namespace Talmud.BenefitFromTheHideAndTwoProofs
open Catalog

def paragraph7 : List String := ["טעמא", "דכתב", "ובעל", "השור", "נקי", "דאי", "מלא", "יאכל", "איסור", "אכילה", "משמע", "איסור", "הנאה", "לא", "משמע"]
def paragraph8 : List String := ["לעולם", "לא", "יאכל", "איסור", "אכילה", "ואיסור", "הנאה", "משמע", "ובעל", "השור", "נקי", "להנאת", "עורו", "הוא", "דאתא", "ואיצטריך", "ס\"ד", "אמינא", "לא", "יאכל", "את", "בשרו", "כתיב", "בשרו", "אין", "עורו", "לא", "קמ\"ל"]
def paragraph9 : List String := ["ולהנך", "תנאי", "דמפקי", "ליה", "להאי", "קרא", "לדרשה", "אחרינא", "לחצי", "כופר", "ולדמי", "וולדות", "הנאת", "עורו", "מנא", "להו", "נפקא", "להו", "מאת", "בשרו", "את", "הטפל", "לבשרו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev hideGround (ownerClause inclusiveParticle : Bool) := ownerClause || inclusiveParticle
abbrev bothCovered (meat ownerClause inclusiveParticle : Bool) := meat && hideGround ownerClause inclusiveParticle

theorem textualCase (m : Bool) :
    ((words.drop 23).take 7 = ["ובעל", "השור", "נקי", "להנאת", "עורו", "הוא", "דאתא"] ∧
     (words.drop 38).take 5 = ["בשרו", "אין", "עורו", "לא", "קמ\"ל"]) ∧
    (bothCovered m false false = false ∧ bothCovered m true false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (o : Bool) :
    ((words.drop 51).take 8 = ["לחצי", "כופר", "ולדמי", "וולדות", "הנאת", "עורו", "מנא", "להו"] ∧
     (words.drop 63).take 3 = ["את", "הטפל", "לבשרו"]) ∧
    (hideGround o true ≠ hideGround o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BenefitFromTheHideAndTwoProofs
