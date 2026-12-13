import VerifiedTalmud.Catalog
/-! 47b:4–5. Compare a blanket exemption for all three proposed cases with one confined to Second Passover. That occasion alone gives the same answer under both readings, so its exemption cannot decide the status of the eighth day. Among these two models, accepting the first-fruits obligation rules out the blanket exemption. The remaining model also retains the overnight duty on the eighth day. This is a comparison of the two proposals. -/
namespace Talmud.YehudahAndTheLimitsOfTheOvernightRule
open Catalog

def paragraph4 : List String := ["וסבר", "ר'", "יהודה", "שמיני", "טעון", "לינה", "והא", "תניא", "רבי", "יהודה", "אומר", "מנין", "לפסח", "שני", "שאינו", "טעון", "לינה", "שנא'", "(דברים", "טז,", "ז)", "ופנית", "בבקר", "והלכת", "לאהליך", "וכתיב", "(דברים", "טז,", "ח)", "ששת", "ימים", "תאכל", "מצות", "את", "שטעון", "ששה", "טעון", "לינה", "את", "שאינו", "טעון", "ששה", "אינו", "טעון", "לינה", "למעוטי", "מאי", "לאו", "למעוטי", "נמי", "שמיני", "של", "חג"]
def paragraph5 : List String := ["לא", "למעוטי", "פסח", "שני", "דכוותיה", "הכי", "נמי", "מסתברא", "דתנן", "הביכורים", "טעונין", "קרבן", "ושיר", "ותנופה", "ולינה", "מאן", "שמעת", "ליה", "דאמר", "תנופה", "רבי", "יהודה", "וקאמר", "טעון", "לינה"]

def words : List String := paragraph4 ++ paragraph5
inductive Occasion where
 | secondPassover | eighth | firstFruits
 deriving DecidableEq
def broad (_ : Occasion) := false
def narrow (x : Occasion) := x != .secondPassover

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (x : Occasion) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["מנין", "לפסח", "שני", "שאינו", "טעון", "לינה"] ∧
     (words.drop 45).take 8 = ["למעוטי", "מאי", "לאו", "למעוטי", "נמי", "שמיני", "של", "חג"] ∧
     (words.drop 53).take 5 = ["לא", "למעוטי", "פסח", "שני", "דכוותיה"]) ∧
    (broad x = narrow x ↔ x = .secondPassover) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 62).take 6 = ["הביכורים", "טעונין", "קרבן", "ושיר", "ותנופה", "ולינה"] ∧
     (words.drop 68).take 7 = ["מאן", "שמעת", "ליה", "דאמר", "תנופה", "רבי", "יהודה"]) ∧
    ((if b then narrow else broad) .firstFruits = true → b = true ∧ (if b then narrow else broad) .eighth = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YehudahAndTheLimitsOfTheOvernightRule
