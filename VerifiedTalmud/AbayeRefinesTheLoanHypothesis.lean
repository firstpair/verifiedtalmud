import VerifiedTalmud.Catalog
/-! 6a:5–7. Compare the common loan wording and the explicit qualification inserted in the revised answer. The objection targets certain recovery. Model the revised concern as a possible debt lacking certainty, without deciding ownership. -/
namespace Talmud.AbayeRefinesTheLoanHypothesis
open Catalog

def paragraph5 : List String := ["אביי", "אמר", "חיישינן", "שמא", "מלוה", "ישנה", "יש", "לו", "עליו"]
def paragraph6 : List String := ["אי", "הכי", "נשקול", "בלא", "שבועה"]
def paragraph7 : List String := ["אלא", "חיישינן", "שמא", "ספק", "מלוה", "ישנה", "יש", "לו", "עליו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev claimed (possible certain : Bool) := possible && !certain
abbrev firstLoan := paragraph5.drop 4
abbrev revisedLoan := paragraph7.drop 4

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["אביי", "אמר", "חיישינן", "שמא", "מלוה", "ישנה", "יש", "לו", "עליו"] ∧
     (words.drop 14).take 9 = ["אלא", "חיישינן", "שמא", "ספק", "מלוה", "ישנה", "יש", "לו", "עליו"]) ∧
    (firstLoan = revisedLoan ∧ paragraph7[3]? = some "ספק") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["אי", "הכי", "נשקול", "בלא", "שבועה"] ∧
     (words.drop 14).take 4 = ["אלא", "חיישינן", "שמא", "ספק"]) ∧
    (claimed p true = false ∧ claimed p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AbayeRefinesTheLoanHypothesis
