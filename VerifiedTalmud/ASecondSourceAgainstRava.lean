import VerifiedTalmud.Catalog
/-! 68b:3. Count one prior source and at most the one additional source proposed here. The question concerns an additional source of refutation. Its success is left conditional. -/
namespace Talmud.ASecondSourceAgainstRava
open Catalog

def words : List String := ["ולאו", "אותביניה", "לרבא", "חדא", "זימנא", "הכי", "קאמרינן", "לימא", "תהוי", "תיובתא", "דרבא", "נמי", "מהא"]

abbrev sources (further : Bool) := if further then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["לרבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["ולאו", "אותביניה", "לרבא", "חדא", "זימנא"]) ∧
    (1 ≤ sources f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["לימא", "תהוי", "תיובתא", "דרבא", "נמי", "מהא"]) ∧
    (sources f > 1 ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ASecondSourceAgainstRava
