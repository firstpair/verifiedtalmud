import VerifiedTalmud.Catalog
/-! 84a:5. The first flag marks that he stands, the second that he is a priest. The tribe was chosen to stand and serve, not to sit. Only a priest who stands serves validly. -/
namespace Talmud.ChosenToStandNotToSit
open Catalog

def words : List String := ["יושב", "מנלן", "אמר", "רבא", "אמר", "רב", "נחמן", "אמר", "קרא", "(דברים", "יח,", "ה)", "כי", "בו", "בחר", "ה'", "אלהיך", "מכל", "שבטיך", "לעמוד", "לשרת", "לעמידה", "בחרתיו", "ולא", "לישיבה"]

abbrev serviceValid (standing priest : Bool) : Bool := standing && priest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 5 = ["אמר", "רבא", "אמר", "רב", "נחמן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 5 = ["אמר", "רב", "נחמן", "אמר", "קרא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 4 = ["לעמידה", "בחרתיו", "ולא", "לישיבה"]) ∧
    (serviceValid false p = false ∧ serviceValid true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 3 = ["כי", "בו", "בחר"]) ∧
    (serviceValid s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.ChosenToStandNotToSit
