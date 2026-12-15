import VerifiedTalmud.Catalog
/-! 117a:12–16. Assume two exceptional texts do not generalize. Count the garments only if permanent storage is required. Accept both replacement examples and vary the rule about teaching from paired exceptions. -/
namespace Talmud.ExceptionalPairsAfterRitualCompletion
open Catalog

def paragraph12 : List String := ["ואימא", "הוא", "לאחר", "כפרה", "כלפני", "כפרה", "מה", "לפני", "כפרה", "יש", "בו", "מעילה", "אף", "לאחר", "כפרה", "יש", "בו", "מעילה", "אין", "לך", "דבר", "שנעשה", "מצותו", "ומועלין", "בו"]
def paragraph13 : List String := ["ולא", "והרי", "תרומת", "הדשן", "דנעשה", "מצותו", "ומועלין", "בו", "דכתיב", "(ויקרא", "ו,", "ג)", "ושמו", "אצל", "המזבח"]
def paragraph14 : List String := ["משום", "דהואי", "תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד", "וכל", "שני", "כתובין", "הבאין", "כאחד", "אין", "מלמדין"]
def paragraph15 : List String := ["הניחא", "לרבנן", "דאמרי", "(ויקרא", "טז,", "כג)", "והניחם", "שם", "מלמד", "שטעונין", "גניזה", "אלא", "לר'", "דוסא", "דאמר", "שלא", "ישתמש", "בהן", "ליום", "הכפורים", "אחר", "מאי", "איכא", "למימר"]
def paragraph16 : List String := ["אלא", "משום", "דהואי", "תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובים", "הבאין", "כאחד", "וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev blocksTransfer (noTeaching ashes companion : Bool) := noTeaching && ashes && companion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((words.drop 70).take 1 = ["דוסא"]) else
  false

theorem textualCase (stored : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 42).take 8 = ["תרומת", "הדשן", "ובגדי", "כהונה", "שני", "כתובין", "הבאין", "כאחד"] ∧
     (words.drop 70).take 8 = ["דוסא", "דאמר", "שלא", "ישתמש", "בהן", "ליום", "הכפורים", "אחר"]) ∧
    (blocksTransfer true true stored = stored) := by
  refine ⟨by decide, ?_⟩
  cases stored <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-dosa» = true ∧
     (words.drop 84).take 8 = ["תרומת", "הדשן", "ועגלה", "ערופה", "שני", "כתובים", "הבאין", "כאחד"] ∧
     (words.drop 92).take 7 = ["וכל", "שני", "כתובים", "הבאין", "כאחד", "אין", "מלמדין"]) ∧
    (blocksTransfer n true true = n ∧ blocksTransfer n true false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ExceptionalPairsAfterRitualCompletion
