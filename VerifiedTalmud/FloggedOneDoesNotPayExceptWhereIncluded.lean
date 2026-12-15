import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32b:6–7. Cases: 0 conspiring witnesses, 1 one who injures another, 2 other flogged offenders. Rabbi Ile’a says “hand for hand” explicitly includes conspiring witnesses in payment; otherwise one who is flogged does not pay. “So shall it be given to him” speaks of something given from hand to hand, which is money, so one who injures pays. -/
namespace Talmud.FloggedOneDoesNotPayExceptWhereIncluded
open Catalog

def paragraph6 : List String := ["ונימא", "כל", "הלוקה", "אינו", "משלם", "א\"ר", "אילעא", "בפירוש", "ריבתה", "תורה", "עדים", "זוממין", "לתשלומין", "היכן", "ריבתה", "תורה", "מכדי", "כתיב", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "(דברים", "יט,", "כא)", "יד", "ביד", "למה", "לי", "דבר", "הניתן", "מיד", "ליד", "ומאי", "ניהו", "ממון"]
def paragraph7 : List String := ["חובל", "בחבירו", "נמי", "מכדי", "כתיב", "(ויקרא", "כד,", "יט)", "כאשר", "עשה", "כן", "יעשה", "לו", "כן", "ינתן", "בו", "למה", "לי", "דבר", "שיש", "בו", "נתינה", "ומאי", "ניהו", "ממון"]

def words : List String := paragraph6 ++ paragraph7
abbrev paysMoney (flogged included : Bool) : Bool := !flogged || included
abbrev included (c : Nat) : Bool := decide (c ≤ 1)
abbrev teaches (p : Person) : Bool := decide (p = «rabbi-ilaa»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilaa» then decide ((words.drop 6).take 1 = ["אילעא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 7).take 6 = ["בפירוש", "ריבתה", "תורה", "עדים", "זוממין", "לתשלומין"]) ∧
    (teaches «rabbi-ilaa» = true ∧ paysMoney true (included 0) = true ∧ paysMoney true (included 2) = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ilaa» = true ∧
     (words.drop 54).take 9 = ["כן", "ינתן", "בו", "למה", "לי", "דבר", "שיש", "בו", "נתינה"]) ∧
    (paysMoney true (included 1) = true ∧ paysMoney false (included 2) = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FloggedOneDoesNotPayExceptWhereIncluded
