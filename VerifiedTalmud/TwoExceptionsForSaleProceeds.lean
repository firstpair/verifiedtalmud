import VerifiedTalmud.Catalog
/-! 58a:7–9. Track transfer of restricted status to proceeds. Assume the two special sources and compare extending their rule to ordinary cases. Keep the particular analogy to sacred proceeds while blocking transfer to unrelated prohibitions. -/
namespace Talmud.TwoExceptionsForSaleProceeds
open Catalog

def paragraph7 : List String := ["מכרן", "וקידש", "בדמיהן", "מקודשת", "מנלן", "מדגלי", "רחמנא", "בעבודת", "כוכבים", "(דברים", "ז,", "כו)", "והיית", "חרם", "כמוהו", "כל", "שאתה", "מהייה", "הימנה", "הרי", "הוא", "כמוהו", "מכלל", "דכל", "איסורים", "שבתורה", "שרו"]
def paragraph8 : List String := ["ונילף", "מינה", "משום", "דהוה", "עבודת", "כוכבים", "ושביעית", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]
def paragraph9 : List String := ["עבודת", "כוכבים", "הא", "דאמרן", "שביעית", "מאי", "היא", "(ויקרא", "כה,", "יב)", "יובל", "היא", "קודש", "תהיה", "לכם", "מה", "קודש", "תופס", "את", "דמיו", "אף", "שביעית", "תופסת", "דמיה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev followsProceeds (idolatry seventh generalize : Bool) := idolatry || seventh || generalize

theorem textualCase (i s : Bool) :
    ((words.drop 0).take 4 = ["מכרן", "וקידש", "בדמיהן", "מקודשת"] ∧
     (words.drop 31).take 7 = ["עבודת", "כוכבים", "ושביעית", "שני", "כתובים", "הבאים", "כאחד"]) ∧
    (followsProceeds i s true ≠ followsProceeds i s false ↔ i = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (g : Bool) :
    ((words.drop 38).take 7 = ["וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"] ∧
     (words.drop 60).take 9 = ["מה", "קודש", "תופס", "את", "דמיו", "אף", "שביעית", "תופסת", "דמיה"]) ∧
    (followsProceeds false true g = true ∧ followsProceeds false false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoExceptionsForSaleProceeds
