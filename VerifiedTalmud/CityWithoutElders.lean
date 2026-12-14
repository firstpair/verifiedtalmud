import VerifiedTalmud.Catalog
/-! 10b:18–19. The variable marks the view that the elders of his city are indispensable. The text does not say which of the two holds it. It does not if “the elders of that city” are indispensable; it does if they are only the proper way to perform the commandment. -/
namespace Talmud.CityWithoutElders
open Catalog

def paragraph18 : List String := ["ועיר", "שאין", "בה", "זקנים", "ר'", "אמי", "ורבי", "אסי", "חד", "אמר", "נעשה", "בה", "בן", "סורר", "ומורה", "וחד", "אמר", "אין", "נעשה", "בה", "בן", "סורר", "ומורה", "למ\"ד", "אין", "נעשה", "בה", "בן", "סורר", "ומורה", "בעינן", "(דברים", "כא,", "יט)", "זקני", "עירו", "וליכא", "למ\"ד", "נעשה", "בה", "בן", "סורר", "ומורה", "מצוה", "בעלמא"]
def paragraph19 : List String := ["ועיר", "שאין", "בה", "זקנים", "ר'", "אמי", "ור'", "אסי", "חד", "אמר", "מביאה", "עגלה", "ערופה", "וחד", "אמר", "אינה", "מביאה", "עגלה", "ערופה", "למ\"ד", "אינה", "מביאה", "עגלה", "ערופה", "בעינן", "(דברים", "כא,", "ג)", "זקני", "העיר", "ההיא", "וליכא", "למאן", "דאמר", "מביאה", "עגלה", "ערופה", "מצוה", "בעלמא"]

def words : List String := paragraph18 ++ paragraph19
abbrev rebelliousSonThere (hasElders eldersIndispensable : Bool) := hasElders || !eldersIndispensable
abbrev bringsHeifer (hasElders eldersIndispensable : Bool) := hasElders || !eldersIndispensable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 3 = ["אמי", "ורבי", "אסי"]) else
  if p = «rabbi-assi» then decide ((words.drop 6).take 3 = ["ורבי", "אסי", "חד"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 17).take 6 = ["אין", "נעשה", "בה", "בן", "סורר", "ומורה"]) ∧
    (rebelliousSonThere false e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 77).take 7 = ["למאן", "דאמר", "מביאה", "עגלה", "ערופה", "מצוה", "בעלמא"]) ∧
    (bringsHeifer false true = false ∧ bringsHeifer false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CityWithoutElders
