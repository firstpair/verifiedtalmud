import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 5:2:6. Aḥa bar Pappus invokes animal rest in response to the injury rationale challenged by the large camel.
MODEL: Compare the coverage of those explanations rather than adjudicating the separate leaning dispute.
-/
namespace Talmud.AnimalRestObjection
open Catalog

def test (v : Person) (risk rest : Prop) := v=«rebbi-ahai-b-pappaios» ∧ (risk ∨ rest)

theorem criterion (i r : Prop) :
    test «rebbi-ahai-b-pappaios» i r ∧ ¬i ↔ r ∧ ¬i := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    (test «rebbi-ahai-b-pappaios» i r ↔ test «rebbi-ahai-b-pappaios» (¬i) r) ↔ r := by
  simp [test] at * <;> grind

end Talmud.AnimalRestObjection
