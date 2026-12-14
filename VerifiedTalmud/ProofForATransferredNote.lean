import VerifiedTalmud.Catalog
/-! 173a:5–7. The first flag marks Abaye’s view, the second a holder who is one of several brothers. Abaye requires proof; Rava does not. The flags are as before. Rava answers that brothers commonly take things from one another; only they need proof. -/
namespace Talmud.ProofForATransferredNote
open Catalog

def paragraph5 : List String := ["דאיתמר", "אותיות", "נקנות", "במסירה", "אביי", "אמר", "צריך", "להביא", "ראיה", "ורבא", "אמר", "אינו", "צריך", "להביא", "ראיה"]
def paragraph6 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "אחד", "מן", "האחין", "שהשטר", "חוב", "יוצא", "מתחת", "ידו", "עליו", "להביא", "ראיה", "מאי", "לאו", "הוא", "הדין", "לאחריני"]
def paragraph7 : List String := ["ורבא", "אמר", "שאני", "אחין", "דשמטו", "מהדדי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev needsProof (abayeView brothers : Bool) : Bool := abayeView || brothers

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 3 = ["אביי", "אמר", "צריך"]) else
  if p = «rava» then decide ((words.drop 9).take 3 = ["ורבא", "אמר", "אינו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["אביי", "אמר", "צריך", "להביא", "ראיה"]) ∧
    (needsProof true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 4 = ["שאני", "אחין", "דשמטו", "מהדדי"]) ∧
    (needsProof false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ProofForATransferredNote
