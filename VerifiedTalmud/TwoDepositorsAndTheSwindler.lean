import VerifiedTalmud.Catalog
/-! 94b:4–6. Each receives a hundred dinars, and the remaining hundred waits until Elijah comes. Rabbi Yosei asks what the swindler loses, and says all three hundred waits until Elijah comes; he is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.TwoDepositorsAndTheSwindler
open Catalog

def paragraph4 : List String := ["ת\"ש", "שנים", "שהפקידו", "אצל", "אחד", "זה", "מנה", "וזה", "מאתים", "זה", "אומר", "מאתים", "שלי", "וזה", "אומר", "מאתים", "שלי", "נותן", "לזה", "מנה", "ולזה", "מנה", "והשאר", "יהא", "מונח", "עד", "שיבא", "אליהו"]
def paragraph5 : List String := ["הכי", "השתא", "התם", "ודאי", "מנה", "למר", "ומנה", "למר", "הכא", "מי", "יימר", "דלאו", "כוליה", "ערובי", "עריב"]
def paragraph6 : List String := ["ת\"ש", "מסיפא", "א\"ר", "יוסי", "א\"כ", "מה", "הפסיד", "הרמאי", "אלא", "הכל", "יהא", "מונח", "עד", "שיבא", "אליהו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev paidNow (yoseView : Bool) : Nat := if yoseView then 0 else 200
abbrev leftOver (yoseView : Bool) : Nat := 300 - paidNow yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 2 = ["א\"ר", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 5 = ["נותן", "לזה", "מנה", "ולזה", "מנה"]) ∧
    (paidNow false = 200 ∧ leftOver false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 3 = ["מה", "הפסיד", "הרמאי"]) ∧
    (paidNow true = 0 ∧ leftOver true = 300) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoDepositorsAndTheSwindler
