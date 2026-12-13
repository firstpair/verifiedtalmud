import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 20b:4-8. The proposed proofs for leaving after sanctification are restricted to an exit of the hands alone.
MODEL: Let i represent a valid initial inner washing, b full departure and r the unresolved retention rule after full departure. Assume only the two forms of departure being compared.
-/
namespace Talmud.ExitWholeBodyUnderdetermination
open Catalog

def test (i b r : Prop) := i ∧ (b → r)

theorem criterion (i b : Prop) :
    test i b True ∧ ¬test i b False ↔ i ∧ b := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test i False r ∧ ¬test i True r ↔ i ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.ExitWholeBodyUnderdetermination
