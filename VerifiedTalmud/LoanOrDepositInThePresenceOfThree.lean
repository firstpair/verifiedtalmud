import VerifiedTalmud.Catalog
/-! 13b:1–2. The flags mark a loan and a deposit. On Rav Pappa’s reading Rav’s ruling covers both alike. The flags mark that the sender died and that he said “give”. The mishna says they do not give after death, and implies they give in his lifetime only when he said “give”, which does not fit a dying man. -/
namespace Talmud.LoanOrDepositInThePresenceOfThree
open Catalog

def paragraph1 : List String := ["קסבר", "רב", "פפא", "כי", "אמר", "רב", "לא", "שנא", "במלוה", "ולא", "שנא", "בפקדון"]
def paragraph2 : List String := ["רב", "זביד", "מ\"ט", "לא", "אמר", "כרב", "פפא", "לא", "מיתוקמא", "מתני'", "בשכיב", "מרע", "ממאי", "מדקתני", "האומר", "תנו", "גט", "זה", "לאשתי", "ושטר", "שחרור", "זה", "לעבדי", "ומת", "לא", "יתנו", "לאחר", "מיתה"]

def words : List String := paragraph1 ++ paragraph2
abbrev transferWorks (loan deposit : Bool) : Bool := loan || deposit
abbrev givesBill (died saidGive : Bool) : Bool := !died && saidGive

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["קסבר", "רב", "פפא"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["כי", "אמר", "רב"]) else
  if p = «rav-zevid» then decide ((words.drop 12).take 2 = ["רב", "זביד"]) else
  false

theorem textualCase (l d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 6).take 6 = ["לא", "שנא", "במלוה", "ולא", "שנא", "בפקדון"]) ∧
    (transferWorks true d = true ∧ transferWorks l true = true ∧ transferWorks false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 36).take 4 = ["לא", "יתנו", "לאחר", "מיתה"]) ∧
    (givesBill true s = false ∧ givesBill false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LoanOrDepositInThePresenceOfThree
