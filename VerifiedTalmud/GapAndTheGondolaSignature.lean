import VerifiedTalmud.Catalog
/-! 87b:5–6. The input counts the empty lines and says whether relatives filled them. A gap of two lines is invalid, but Ḥizkiya says that if he filled it with relatives it is valid. The first flag marks Zeiri’s teaching, the second witnesses signing a gondalit (a sloping row). Our tanna may speak of a gondalit, where all signed as one. -/
namespace Talmud.GapAndTheGondolaSignature
open Catalog

def paragraph5 : List String := ["וכ\"ת", "כיון", "דמופלג", "בשני", "שיטין", "לא", "והאמר", "חזקיה", "מלאהו", "בקרובים", "כשר"]
def paragraph6 : List String := ["הא", "תני", "זעירי", "שניהן", "כשרין", "ותנא", "דידן", "דלמא", "גונדלית", "חתים", "וכולהו", "אחד", "הוא", "דחתימי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev validGap (lines : Nat) (filledRelatives : Bool) : Bool := decide (lines < 2) || filledRelatives
abbrev bothValid (zeiriView gondalit : Bool) : Bool := zeiriView && !gondalit

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 7).take 1 = ["חזקיה"]) else
  if p = «zeiri» then decide ((words.drop 12).take 2 = ["תני", "זעירי"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 8).take 3 = ["מלאהו", "בקרובים", "כשר"]) ∧
    (validGap 2 true = true ∧ validGap 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 16).take 5 = ["ותנא", "דידן", "דלמא", "גונדלית", "חתים"]) ∧
    (bothValid true false = true ∧ bothValid z true = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.GapAndTheGondolaSignature
