import VerifiedTalmud.Catalog
/-! 86a:21–23. Rav: “we learned his handwriting”. The flags mark a bill in the husband’s own hand and a dated bill; the number counts the signing witnesses. With two witnesses none of the mishna’s three defective cases applies. The Gemara assigns it to the last clause: a dated bill with one witness is a defective bill whose child is fit only if written in the husband’s own hand. -/
namespace Talmud.HisHandwritingWithOneWitness
open Catalog

def paragraph21 : List String := ["כתב", "בכתב", "ידו", "ואין", "עליו", "עדים:", "אמר", "רב", "כתב", "ידו", "שנינו"]
def paragraph22 : List String := ["אהייא", "אילימא", "ארישא", "פשיטא", "כתב", "ידו", "קתני"]
def paragraph23 : List String := ["ואלא", "אמצעיתא", "הרי", "יש", "עליו", "עדים", "אלא", "אסיפא", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev invalidChildFit (ownHand dated : Bool) (witnesses : Nat) : Bool := ownHand && dated && witnesses == 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 4 = ["אמר", "רב", "כתב", "ידו"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["כתב", "ידו", "שנינו"]) ∧
    (invalidChildFit h d 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 26).take 8 = ["יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד"]) ∧
    (invalidChildFit true true 1 = true ∧ invalidChildFit false true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisHandwritingWithOneWitness
