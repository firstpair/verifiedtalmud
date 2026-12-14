import VerifiedTalmud.Catalog
/-! 14a:17–18. The flags mark the merchants’ request and his consent. They asked to acquire from him and he said yes. The flags mark an act of acquisition and a debt. Without it he did not bind himself as a borrower, the slave of the lender. -/
namespace Talmud.CloaksAndTheBorrowerServant
open Catalog

def paragraph17 : List String := ["רב", "ששת", "הוה", "ליה", "אשרתא", "דסרבלי", "במחוזא", "א\"ל", "לרב", "יוסף", "בר", "חמא", "בהדי", "דאתית", "אייתינהו", "ניהלי", "אזל", "יהבינהו", "ליה", "אמרי", "ליה", "ניקני", "מינך", "אמר", "להו", "אין"]
def paragraph18 : List String := ["לסוף", "אישתמיט", "להו", "כי", "אתא", "לגביה", "אמר", "ליה", "שפיר", "עבדת", "דלא", "שוית", "נפשך", "(משלי", "כב,", "ז)", "עבד", "לוה", "לאיש", "מלוה", "לישנא", "אחרינא", "שפיר", "עבדת", "עבד", "לוה", "לאיש", "מלוה"]

def words : List String := paragraph17 ++ paragraph18
abbrev agreed (asked consented : Bool) := asked && consented
abbrev servant (acquired owes : Bool) := acquired && owes

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 2 = ["רב", "ששת"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 8).take 4 = ["לרב", "יוסף", "בר", "חמא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 21).take 5 = ["ניקני", "מינך", "אמר", "להו", "אין"]) ∧
    (agreed true c = c ∧ agreed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 42).take 4 = ["עבד", "לוה", "לאיש", "מלוה"]) ∧
    (servant false o = false ∧ servant true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CloaksAndTheBorrowerServant
