import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124b:9-12. Rava interprets Rabbi Akiva’s criterion for carrying as requiring eligibility for contact on every side.
MODEL: Compare inner and outer contact possibilities for the stated hide.
-/
namespace Talmud.ContactCoverage
open Catalog

def test (v : Person) (inside outside : Prop) := v=«rabbi-akiva» ∧ inside ∧ outside

theorem gap (i o : Prop) :
    ((i ∨ o) ∧ ¬test «rabbi-akiva» i o) ↔ ¬(i ↔ o) := by
  simp [test] at * <;> grind

theorem objection (i o : Prop) (h : i) :
    (¬test «rabbi-akiva» i o ↔ ¬o) := by
  simp [test] at * <;> grind

end Talmud.ContactCoverage
