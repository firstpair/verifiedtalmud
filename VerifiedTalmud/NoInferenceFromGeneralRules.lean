import VerifiedTalmud.Catalog
/-! 27a:2. The first flag marks a general rule, the second a rule that says “except”. One does not infer from general rules. Even then: listing exceptions does not make the rule exhaustive. -/
namespace Talmud.NoInferenceFromGeneralRules
open Catalog

def words : List String := ["גמ׳", "א\"ר", "יוחנן", "אין", "למידין", "מן", "הכללות", "ואפילו", "במקום", "שנאמר", "בו", "חוץ"]

abbrev inferable (generalRule saysExcept : Bool) : Bool := !generalRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["אין", "למידין", "מן", "הכללות"]) ∧
    (inferable true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["ואפילו", "במקום", "שנאמר", "בו", "חוץ"]) ∧
    (inferable true true = inferable true false ∧ inferable false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoInferenceFromGeneralRules
