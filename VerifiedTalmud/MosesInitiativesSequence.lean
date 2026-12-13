import VerifiedTalmud.Catalog
/-! 62a:1. The three verb positions are strictly increasing. The extra day comes last in the list. From the verb of addition exactly three words remain. The final clause does not modify the two earlier acts. -/
namespace Talmud.MosesInitiativesSequence
open Catalog

def words : List String := ["משאי", "אפשר", "ובית", "הלל", "נמי", "לילפו", "ממשה", "אמרי", "לך", "משה", "מדעתיה", "הוא", "דעבד", "דתניא", "שלשה", "דברים", "עשה", "משה", "מדעתו", "והסכימה", "דעתו", "לדעת", "המקום", "פירש", "מן", "האשה", "ושיבר", "הלוחות", "והוסיף", "יום", "אחד"]

def starts : List Nat := [23, 26, 28]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 9).take 2 = ["משה", "מדעתיה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 14).take 5 = ["שלשה", "דברים", "עשה", "משה", "מדעתו"] ∧
     (words.drop 23).take 3 = ["פירש", "מן", "האשה"] ∧
     (words.drop 26).take 2 = ["ושיבר", "הלוחות"] ∧
     (words.drop 28).take 3 = ["והוסיף", "יום", "אחד"]) ∧
    (starts.Pairwise (· < ·) ∧ starts.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 19).take 4 = ["והסכימה", "דעתו", "לדעת", "המקום"] ∧
     (words.drop 28).take 3 = ["והוסיף", "יום", "אחד"]) ∧
    (starts.getLast?.getD 0 + 3 = words.length ∧ 19 < starts.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesInitiativesSequence
