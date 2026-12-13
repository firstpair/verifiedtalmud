import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 18a:10. Rav’s reported account makes the additional request hypothetical and Shmuel reports that it was actually made and granted.
MODEL: Separate the conditional about trimming the mustache from the factual assertion, without construing silence as proof the request was absent.
-/
namespace Talmud.HypotheticalMourningRequest
open Catalog

def test (v : Person) (r p : Prop) := v=«rav» ∧ (r → p) ∨ v=«shmuel-(amora)» ∧ r ∧ p

theorem criterion (r p : Prop) :
    test «rav» r p ∧ ¬test «shmuel-(amora)» r p ↔ ¬r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r p : Prop) (q : test «rav» r p) :
    (test «shmuel-(amora)» r p ↔ r) ∧ (¬p → ¬r) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.HypotheticalMourningRequest
