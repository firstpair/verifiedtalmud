import VerifiedTalmud.Catalog
/-! 56b:9–11. First flag: the husband took responsibility for the movables; second: the view of Rabbi Yosei (the Tanna). The first tanna allows it with a guarantee; Rabbi Yosei objects even then, since movables are not fixed and lose value. First flag: she may lose part of the contract; second: she knows of the reduction and waives it. Rabbi Yosei is concerned only where she does not know. -/
namespace Talmud.MovablesForTheMarriageContract
open Catalog

def paragraph9 : List String := ["וסבר", "רבי", "יוסי", "רשאי", "ורמינהי", "אין", "עושין", "כתובת", "אשה", "מטלטלין", "מפני", "תיקון", "העולם", "אמר", "רבי", "יוסי", "וכי", "מה", "תיקון", "העולם", "יש", "בזו", "והלא", "אין", "קצובין", "ופוחתין"]
def paragraph10 : List String := ["תנא", "קמא", "נמי", "אין", "עושין", "קאמר", "אלא", "לאו", "הכי", "קאמר", "במה", "דברים", "אמורים", "בשלא", "קבל", "עליו", "אחריות", "אבל", "קבל", "עליו", "אחריות", "עושין", "ואתא", "רבי", "יוסי", "למימר", "כי", "קיבל", "עליו", "אחריות", "אמאי", "עושין", "והלא", "אין", "קצובין", "ופוחתין"]
def paragraph11 : List String := ["השתא", "ומה", "התם", "דדלמא", "פחתי", "חייש", "רבי", "יוסי", "הכא", "דודאי", "קא", "פחתה", "לא", "כל", "שכן", "הכי", "השתא", "התם", "לא", "ידעה", "דתחיל", "הכא", "ידעה", "וקא", "מחלה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mayDepend (guaranteed yoseView : Bool) : Bool := guaranteed && !yoseView
abbrev concern (mayLose knowsAndWaives : Bool) : Bool := mayLose && !knowsAndWaives

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 43).take 5 = ["אבל", "קבל", "עליו", "אחריות", "עושין"]) ∧
    (mayDepend true false = true ∧ mayDepend false false = false ∧ mayDepend g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 83).take 4 = ["הכא", "ידעה", "וקא", "מחלה"]) ∧
    (concern true false = true ∧ concern l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MovablesForTheMarriageContract
