import VerifiedTalmud.Catalog
/-! 65b:4–7. Assume raising a fitted garment is unavailable during service. The identification of limb transport as priestly prevents treating it as the wood case. In the wet courtyard the raised route accounts for the limbs and blood. The wording correction specifies the altar destination of the parts placed in the basin. It does not require that the preparer carry out the later burning. -/
namespace Talmud.FitGarmentsAndTheWalkway
open Catalog

def paragraph4 : List String := ["והא", "קמתווסי", "מאנייהו", "(ותנן)", "היו", "בגדיו", "מטושטשין", "ועבד", "עבודתו", "פסולה", "וכי", "תימא", "דמדלו", "להו", "למאנייהו", "והתניא", "(ויקרא", "ו,", "ג)", "מדו", "בד", "מדו", "כמדתו", "שלא", "יחסר", "ולא", "יותיר", "בהולכת", "איברין", "לכבש", "דלאו", "עבודה", "היא"]
def paragraph5 : List String := ["ולא", "והא", "מדבעי", "כהונה", "עבודה", "היא", "דתניא", "(ויקרא", "א,", "יג)", "והקריב", "הכהן", "את", "הכל", "המזבחה", "זו", "הולכת", "אברים", "לכבש", "אלא", "בהולכת", "עצים", "למערכה", "דלאו", "עבודה", "היא"]
def paragraph6 : List String := ["בהולכת", "אברים", "לכבש", "ובהולכת", "דם", "מיהא", "היכי", "אזלי", "דמסגי", "אאיצטבי:"]
def paragraph7 : List String := ["כיצד", "תולין", "ומפשיטין", "וכו'", "קרעו", "והוציאו", "את", "אמוריו", "נתנם", "במגיס", "להקטירם:", "אטו", "הוא", "גופיה", "הוה", "מקטר", "להו", "אימא", "להקטירן", "ע\"ג", "המזבח:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
inductive Load where
  | limbs | blood | wood
  deriving DecidableEq
def needsWalkway (l : Load) (wet : Bool) := wet && l != .wood
def prepared (forAltar _samePerson : Bool) := forAltar

theorem textualCase (l : Load) :
    ((words.drop 4).take 3 = ["היו", "בגדיו", "מטושטשין"] ∧
     (words.drop 21).take 2 = ["מדו", "כמדתו"] ∧
     (words.drop 48).take 4 = ["זו", "הולכת", "אברים", "לכבש"] ∧
     (words.drop 53).take 3 = ["בהולכת", "עצים", "למערכה"] ∧
     (words.drop 67).take 2 = ["דמסגי", "אאיצטבי:"]) ∧
    (needsWalkway l true = false ↔ l = .wood) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    ((words.drop 77).take 3 = ["נתנם", "במגיס", "להקטירם:"] ∧
     (words.drop 87).take 3 = ["להקטירן", "ע\"ג", "המזבח:"]) ∧
    (prepared a true = prepared a false ∧ prepared a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FitGarmentsAndTheWalkway
