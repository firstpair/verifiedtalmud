import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 25b:2-3. Rabba bar Avuha limits the dispute, excluding the ailonit from both drinking and settlement under the reported consensus.
MODEL: Test consistency with this exclusion only. Leave the other classes unresolved.
-/
namespace Talmud.AgreedExclusion
open Catalog

def test (v : Person) (ailonit drinks paid : Prop) := v=«rabbah-b-avuha» ∧ (ailonit → ¬drinks ∧ ¬paid)

theorem exclude (a d p : Prop) (h : test «rabbah-b-avuha» a d p) (k : d ∨ p) :
    ¬a := by
  simp [test] at * <;> grind

theorem ambiguity (d p : Prop) :
    (test «rabbah-b-avuha» True d p ∧ test «rabbah-b-avuha» False d p) ↔ ¬d ∧ ¬p := by
  simp [test] at * <;> grind

end Talmud.AgreedExclusion
