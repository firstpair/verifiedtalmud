import VerifiedTalmud.Catalog
/-! 167b:1–3. First denotes borrower, seller or groom respectively. Model authorization only, with the required presence assumed for each consenting party. In a sale the seller may request alone and the purchaser pays. In a loan the borrower may request alone and pays. -/
namespace Talmud.ThePartyWhoOrdersTheDeed
open Catalog

def paragraph1 : List String := ["כותבין", "שטר", "ללוה", "אע\"פ", "שאין", "מלוה", "עמו", "ואין", "כותבין", "למלוה", "עד", "שיהא", "לוה", "עמו", "והלוה", "נותן", "שכר"]
def paragraph2 : List String := ["כותבין", "שטר", "למוכר", "אע\"פ", "שאין", "לוקח", "עמו", "ואין", "כותבין", "ללוקח", "עד", "שיהא", "מוכר", "עמו", "והלוקח", "נותן", "שכר"]
def paragraph3 : List String := ["אין", "כותבין", "שטרי", "אירוסין", "ונשואין", "אלא", "מדעת", "שניהם", "והחתן", "נותן", "שכר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
inductive Deed where | loan | sale | marriage deriving DecidableEq
open Deed
abbrev consent (kind : Deed) (first second : Bool) := first && (kind != marriage || second)
abbrev firstPays (kind : Deed) := kind != sale

theorem textualCase (k : Deed) :
    ((words.drop 0).take 3 = ["כותבין", "שטר", "ללוה"] ∧
     (words.drop 17).take 3 = ["כותבין", "שטר", "למוכר"] ∧
     (words.drop 34).take 8 = ["אין", "כותבין", "שטרי", "אירוסין", "ונשואין", "אלא", "מדעת", "שניהם"]) ∧
    (consent k true false = false ↔ k = marriage) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    ((words.drop 14).take 3 = ["והלוה", "נותן", "שכר"] ∧
     (words.drop 31).take 3 = ["והלוקח", "נותן", "שכר"] ∧
     (words.drop 42).take 3 = ["והחתן", "נותן", "שכר"]) ∧
    (consent sale true false = true ∧ firstPays sale = false ∧ consent loan true false = true ∧ firstPays loan = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePartyWhoOrdersTheDeed
