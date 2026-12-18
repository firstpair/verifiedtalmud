import VerifiedTalmud.Catalog
/-! 18a:1. Number the sister 0 and the mother 1. Rav Yehuda at 17b:15 forbids the mother, because the bond remains after death. The baraita permits the sister whether or not the bond remains. -/
namespace Talmud.BondNotLostWithoutCause
open Catalog

def words : List String := ["הוה", "אמינא", "מחיים", "אבל", "לאחר", "מיתה", "פקעה", "לה", "זיקה", "קמ\"ל", "דזיקה", "בכדי", "לא", "פקעה", "לימא", "מסייע", "ליה", "יבמתו", "שמתה", "מותר", "באחותה", "באחותה", "אין", "באמה", "לא"]

def context17bp15 : List String := ["ורב", "יהודה", "אמר", "שומרת", "יבם", "שמתה", "אסור", "באמה", "אלמא", "קסבר", "יש", "זיקה", "ולימא", "הלכה", "כדברי", "האומר", "יש", "זיקה"]
abbrev forbidden2176 (bondRemains : Bool) (relative : Nat) : Bool := bondRemains && relative == 1
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context17bp15.drop 0).take 2 = ["ורב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 9).take 5 = ["קמ\"ל", "דזיקה", "בכדי", "לא", "פקעה"]) ∧
    (forbidden2176 true 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 4 = ["באחותה", "אין", "באמה", "לא"]) ∧
    (forbidden2176 b 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BondNotLostWithoutCause
