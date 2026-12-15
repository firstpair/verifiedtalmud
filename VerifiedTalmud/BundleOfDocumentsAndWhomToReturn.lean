import VerifiedTalmud.Catalog
/-! 20a:5. The number is the count of documents, the flag says they are tied together. Three tied documents form a bundle; two do not. The first flag says one person borrowed in all the documents, the second that one person lent in all of them. One borrower from three lenders: return to the borrower; three borrowers from one lender: return to the lender. רשב״ג in a Mishnah is taken to be Rabban Shimon ben Gamliel II. -/
namespace Talmud.BundleOfDocumentsAndWhomToReturn
open Catalog

def words : List String := ["מצא", "בחפיסה", "או", "בדלוסקמא", "תכריך", "של", "שטרות", "או", "אגודה", "של", "שטרות", "הרי", "זה", "יחזיר", "וכמה", "אגודה", "של", "שטרות", "שלשה", "קשורין", "זה", "בזה", "רשב\"ג", "אומר", "אחד", "הלוה", "משלשה", "יחזיר", "ללוה", "שלשה", "הלוין", "מן", "האחד", "יחזיר", "למלוה"]

abbrev bundle (n : Nat) (tied : Bool) : Bool := tied && decide (3 ≤ n)
abbrev toBorrower (oneBorrower oneLender : Bool) : Bool := oneBorrower && !oneLender

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 22).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 8 = ["וכמה", "אגודה", "של", "שטרות", "שלשה", "קשורין", "זה", "בזה"]) ∧
    (bundle 3 t = t ∧ bundle 2 t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b l : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 24).take 5 = ["אחד", "הלוה", "משלשה", "יחזיר", "ללוה"]) ∧
    (toBorrower true false = true ∧ toBorrower false true = false ∧ toBorrower b l = (b && !l)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases l <;> decide

end Talmud.BundleOfDocumentsAndWhomToReturn
