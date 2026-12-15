import VerifiedTalmud.Catalog
/-! 10a:15. The argument appeals to the scriptural wording before introducing the comparison with an explicit qualification. The final expression puts the borrower in the dependent position and repeats the lender term from the verse. This is a metaphor. -/
namespace Talmud.YohanansReadingOfTheLoanMetaphor
open Catalog

def words : List String := ["א\"ר", "יוחנן", "מאי", "דכתיב", "(משלי", "יט,", "יז)", "מלוה", "ה'", "חונן", "דל", "אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו", "כביכול", "עבד", "לוה", "לאיש", "מלוה"]

abbrev positions73 := (words.drop (words.idxOf "כביכול" + 1))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 3 = ["יוחנן", "מאי", "דכתיב"] ∧
     (words.drop 7).take 4 = ["מלוה", "ה'", "חונן", "דל"] ∧
     (words.drop 11).take 6 = ["אלמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו"]) ∧
    (words.idxOf "מלוה" < words.idxOf "אלמלא" ∧ words.idxOf "לאומרו" + 1 = words.idxOf "כביכול" ∧ words.idxOf "כביכול" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 5 = ["כביכול", "עבד", "לוה", "לאיש", "מלוה"]) ∧
    (positions73 = ["עבד","לוה","לאיש","מלוה"] ∧ words.count "מלוה" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohanansReadingOfTheLoanMetaphor
