import VerifiedTalmud.Catalog
/-! 6a:6. Hold the specified mixture fixed. The distinction in the teaching turns on the maker’s purpose. For smelling alone the coordinates record liability for making and liability for misuse. Exemption on the first count leaves the second intact. -/
namespace Talmud.IntendedUseAndActualEnjoyment
open Catalog

def words : List String := ["המפטם", "את", "הקטרת:", "ת\"ר", "המפטם", "את", "הקטרת", "ללמד", "בה", "או", "למוסרה", "לציבור", "פטור", "להריח", "בה", "חייב", "והמריח", "בה", "פטור", "אלא", "שמעל"]

inductive Purpose where | teach | publicUse | fragrance deriving DecidableEq
open Purpose
abbrev blendingLiability (p : Purpose) := p = fragrance
abbrev smellingAlone := (false,true)

theorem textualCase (p : Purpose) :
    ((words.drop 7).take 9 = ["ללמד", "בה", "או", "למוסרה", "לציבור", "פטור", "להריח", "בה", "חייב"]) ∧
    (¬ blendingLiability p ↔ p = teach ∨ p = publicUse) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 16).take 5 = ["והמריח", "בה", "פטור", "אלא", "שמעל"]) ∧
    (blendingLiability fragrance ∧ smellingAlone.1 = false ∧ smellingAlone.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntendedUseAndActualEnjoyment
