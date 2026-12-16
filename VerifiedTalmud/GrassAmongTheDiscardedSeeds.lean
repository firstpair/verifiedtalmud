import VerifiedTalmud.Catalog
/-! 110a:9. Model the objection as a possible prior claim with no abandonment. In the reply the owners’ despair answers the concern even granting prior ownership. Treat the observation as evidence of abandonment in this particular case. The inference runs from grass to despair and leaves the converse open. -/
namespace Talmud.GrassAmongTheDiscardedSeeds
open Catalog

def words : List String := ["ודלמא", "דגזל", "הוה", "אמר", "ליה", "יאוש", "בעלים", "הוה", "דקדחו", "בהו", "חילפי"]

abbrev concern164 (claimed despair : Bool) := claimed && !despair
abbrev inference164 (grass despair : Bool) := grass = true → despair = true

theorem textualCase (c : Bool) :
    ((words.drop 0).take 3 = ["ודלמא", "דגזל", "הוה"] ∧
     (words.drop 5).take 3 = ["יאוש", "בעלים", "הוה"]) ∧
    (concern164 c true = false ∧ concern164 c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    ((words.drop 5).take 6 = ["יאוש", "בעלים", "הוה", "דקדחו", "בהו", "חילפי"]) ∧
    ((inference164 true d → concern164 true d = false) ∧ inference164 false d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GrassAmongTheDiscardedSeeds
