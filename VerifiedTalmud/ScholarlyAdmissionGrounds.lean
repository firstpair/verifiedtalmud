import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 53a:13-14. Rabbi Perida examines whether learnedness or distinguished lineage warrants welcoming the visitor.
MODEL: Use only the three discussed combinations with at least one credential present. Model the observed positive or negative assessment.
-/
namespace Talmud.ScholarlyAdmissionGrounds
open Catalog

def test (v : Person) (t l p : Prop) := v=«rabbi-perida» ∧ ((t ∨ l) ∧ (p ↔ t))

theorem criterion (l p : Prop) :
    test «rabbi-perida» True l p ∧ test «rabbi-perida» False l (¬p) ↔ l ∧ p := by
  simp [test] at * <;> grind

theorem boundary (t p : Prop) :
    test «rabbi-perida» t True p ∧ test «rabbi-perida» t False p ↔ t ∧ p := by
  simp [test] at * <;> grind

end Talmud.ScholarlyAdmissionGrounds
