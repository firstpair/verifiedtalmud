import VerifiedTalmud.Catalog
/-! 22a:4–6. The first flag says the animal was lost, the second that the owner already achieved atonement. One that merely passed its year is viewed as grazing in a cemetery: it is not left to die. The ruling of death refers to the animal that was lost and found blemished after the owner achieved atonement; only both together send it to die. -/
namespace Talmud.OverYearSinOfferingGrazes
open Catalog

def paragraph4 : List String := ["אמר", "ריש", "לקיש", "חטאת", "שעיברה", "שנתה", "רואין", "אותה", "כאילו", "עומדת", "בבית", "הקברות", "ורועה"]
def paragraph5 : List String := ["תנן", "שעיברה", "שנתה", "ואבדה", "ונמצאת", "בעלת", "מום", "אם", "אחר", "שכיפרו", "בעלים", "מתה", "תיובתא", "דריש", "לקיש"]
def paragraph6 : List String := ["אמר", "לך", "ריש", "לקיש", "כי", "קתני", "רישא", "מתה", "אאבדה", "ונמצאת", "בעלת", "מום", "אם", "אחר", "שכיפרו", "בעלים", "תמות"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev leftToDie (lost afterAtonement : Bool) : Bool := lost && afterAtonement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 7 = ["רואין", "אותה", "כאילו", "עומדת", "בבית", "הקברות", "ורועה"]) ∧
    (leftToDie false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 5 = ["כי", "קתני", "רישא", "מתה", "אאבדה"]) ∧
    (leftToDie true true = true ∧ leftToDie true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.OverYearSinOfferingGrazes
