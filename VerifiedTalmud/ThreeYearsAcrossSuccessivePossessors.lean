import VerifiedTalmud.Catalog
/-! 42a:5–7. Assume uninterrupted qualifying possession and a recognized succession. Count years in father, son and buyer order. In the second baraita ownership changes opposite a continuing possessor. Rav Pappa distinguishes an unspecified sale of fields. -/
namespace Talmud.ThreeYearsAcrossSuccessivePossessors
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "אכלה", "האב", "שנה", "והבן", "שתים", "האב", "שתים", "והבן", "שנה", "האב", "שנה", "והבן", "שנה", "והלוקח", "שנה", "הרי", "זו", "חזקה"]
def paragraph6 : List String := ["למימרא", "דלוקח", "אית", "ליה", "קלא", "ורמינהי", "אכלה", "בפני", "האב", "שנה", "ובפני", "הבן", "שתים", "בפני", "האב", "שתים", "ובפני", "הבן", "שנה", "בפני", "האב", "שנה", "ובפני", "הבן", "שנה", "ובפני", "לוקח", "שנה", "הרי", "זו", "חזקה", "ואי", "סלקא", "דעתך", "לוקח", "אית", "ליה", "קלא", "אין", "לך", "מחאה", "גדולה", "מזו"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "כי", "תניא", "ההיא", "במוכר", "שדותיו", "סתם:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev termMet (father son buyer : Nat) : Prop := 3 ≤ father + son + buyer
abbrev saleProtest (publicSale specified : Bool) := publicSale && specified

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 64).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 18 = ["אכלה", "האב", "שנה", "והבן", "שתים", "האב", "שתים", "והבן", "שנה", "האב", "שנה", "והבן", "שנה", "והלוקח", "שנה", "הרי", "זו", "חזקה"]) ∧
    (termMet 1 2 0 ∧ termMet 2 1 0 ∧ termMet 1 1 1) := by
  refine ⟨by decide, ?_⟩
  unfold termMet; omega

theorem consequence (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 58).take 5 = ["אין", "לך", "מחאה", "גדולה", "מזו"] ∧
     (words.drop 63).take 9 = ["אמר", "רב", "פפא", "כי", "תניא", "ההיא", "במוכר", "שדותיו", "סתם:"]) ∧
    (saleProtest p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreeYearsAcrossSuccessivePossessors
