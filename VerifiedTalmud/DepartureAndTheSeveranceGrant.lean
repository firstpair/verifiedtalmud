import VerifiedTalmud.Catalog
/-! 16b:19–20. The repeated language of sending extends the grant to Jubilee, death of the master and the maidservant’s signs of maturity. Meir includes redemption by payment. Both readings exclude flight itself, leaving subsequent completion aside. -/
namespace Talmud.DepartureAndTheSeveranceGrant
open Catalog

def paragraph19 : List String := ["מנה\"מ", "דת\"ר", "יכול", "לא", "יהו", "מעניקים", "אלא", "ליוצא", "בשש", "מנין", "לרבות", "יוצא", "ביובל", "ובמיתת", "האדון", "ואמה", "העבריה", "בסימנין", "ת\"ל", "(דברים", "טו,", "יב)", "תשלחנו", "וכי", "תשלחנו"]
def paragraph20 : List String := ["יכול", "שאני", "מרבה", "בורח", "ויוצא", "בגרעון", "כסף", "ת\"ל", "וכי", "תשלחנו", "חפשי", "מעמך", "מי", "ששילוחו", "מעמך", "יצא", "בורח", "ויוצא", "בגרעון", "כסף", "שאין", "שילוחו", "מעמך", "רמ\"א", "בורח", "אין", "מעניקין", "לו", "דאין", "שילוחו", "מעמך", "אבל", "יוצא", "בגרעון", "כסף", "ששילוחו", "מעמך"]

def words : List String := paragraph19 ++ paragraph20
inductive ExitKind where | term | jubilee | death | signs | flight | payment
abbrev grant (meir : Bool) : ExitKind → Bool
  | .flight => false
  | .payment => meir
  | _ => true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 48).take 1 = ["רמ\"א"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 7 = ["יוצא", "ביובל", "ובמיתת", "האדון", "ואמה", "העבריה", "בסימנין"]) ∧
    (grant m .term = true ∧ grant m .jubilee = true ∧ grant m .death = true ∧ grant m .signs = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 49).take 4 = ["בורח", "אין", "מעניקין", "לו"] ∧
     (words.drop 56).take 6 = ["אבל", "יוצא", "בגרעון", "כסף", "ששילוחו", "מעמך"]) ∧
    (grant m .flight = false ∧ grant m .payment = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DepartureAndTheSeveranceGrant
