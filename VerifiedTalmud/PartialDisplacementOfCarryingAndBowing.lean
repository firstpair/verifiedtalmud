import VerifiedTalmud.Catalog
/-! 4b:4–7. Fix an exempted form and vary retention of a second prohibited form. Use the same distinction for bowing without deciding the wider dilemma. -/
namespace Talmud.PartialDisplacementOfCarryingAndBowing
open Catalog

def paragraph4 : List String := ["ת\"ש", "יש", "שבת", "בתורה", "אבל", "המוציא", "מרה\"י", "לרה\"ר", "פטור", "ואמאי", "הא", "עקריין", "להוצאה", "כל", "עיקר"]
def paragraph5 : List String := ["התם", "נמי", "כדשנין"]
def paragraph6 : List String := ["ת\"ש", "יש", "עבודת", "כוכבים", "בתורה", "אבל", "המשתחוה", "פטור", "ואמאי", "והא", "עקריין", "להשתחויה", "כל", "עיקר"]
def paragraph7 : List String := ["אמרי", "השתחויה", "נמי", "כדשנין"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev partialRule (exempt retained : Bool) := exempt && retained
abbrev wholeRemoval (exempt retained : Bool) := exempt && !retained

theorem textualCase (r : Bool) :
    ((words.drop 10).take 5 = ["הא", "עקריין", "להוצאה", "כל", "עיקר"] ∧
     (words.drop 15).take 3 = ["התם", "נמי", "כדשנין"]) ∧
    (partialRule true r = r ∧ wholeRemoval true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 27).take 5 = ["והא", "עקריין", "להשתחויה", "כל", "עיקר"] ∧
     (words.drop 33).take 3 = ["השתחויה", "נמי", "כדשנין"]) ∧
    (wholeRemoval e true = false ∧ partialRule e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PartialDisplacementOfCarryingAndBowing
