import VerifiedTalmud.Catalog
/-! 56b:4–6. Use eligibility for sacrificial status at the outset and a distinct flag for a later blemish. Compare the two readings of the verse. The suggested exclusion is challenged as already obvious. This does not settle the further interpretation of the verse. -/
namespace Talmud.MeirOnAnAlreadyBlemishedAnimal
open Catalog

def paragraph4 : List String := ["לא", "נחלקו", "אלא", "במטיל", "מום", "בבעל", "מום", "ר'", "מאיר", "סבר", "כל", "מום", "לא", "יהיה", "בו", "ורבנן", "סברי", "(ויקרא", "כב,", "כא)", "תמים", "יהיה", "לרצון"]
def paragraph5 : List String := ["ור'", "מאיר", "נמי", "הכתיב", "תמים", "יהיה", "לרצון", "ההוא", "למעוטי", "בעל", "מום", "מעיקרא"]
def paragraph6 : List String := ["בעל", "מום", "מעיקרא", "דיקלא", "בעלמא", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev speaker := «rabbi-meir»
abbrev covered (meir eligible already : Bool) := eligible && (meir || !already)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["לא", "נחלקו", "אלא", "במטיל", "מום", "בבעל", "מום"] ∧
     (words.drop 7).take 8 = ["ר'", "מאיר", "סבר", "כל", "מום", "לא", "יהיה", "בו"] ∧
     (words.drop 15).take 2 = ["ורבנן", "סברי"]) ∧
    (speaker = «rabbi-meir» ∧ (covered true e b ≠ covered false e b ↔ e = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 30).take 5 = ["ההוא", "למעוטי", "בעל", "מום", "מעיקרא"] ∧
     (words.drop 35).take 6 = ["בעל", "מום", "מעיקרא", "דיקלא", "בעלמא", "הוא"]) ∧
    (covered m false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeirOnAnAlreadyBlemishedAnimal
