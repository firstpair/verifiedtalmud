import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 8a:13-15. Ulla attributes the larger panel to concern about rumors. Rava invokes honor after a panel of twenty-three dispersed.
MODEL: Model when the stated explanation supplies a reason for the larger panel, isolating the two triggering circumstances.
-/
namespace Talmud.ReturningJudges
open Catalog

def test (v : Person) (publicity prior : Prop) := (v=«ulla» ∧ publicity) ∨ (v=«rava» ∧ prior)

theorem independence (p q : Prop) :
    (test «ulla» p q ↔ test «rava» p q) ↔ (p ↔ q) := by
  simp [test,«ulla»,«rava»] at * <;> grind

theorem history (p : Prop) :
    test «rava» p True ∧ ¬test «rava» p False ∧ (test «ulla» p True ↔ test «ulla» p False) := by
  simp [test,«ulla»,«rava»] at * <;> grind

end Talmud.ReturningJudges
