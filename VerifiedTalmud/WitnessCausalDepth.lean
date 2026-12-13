import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 32a:19-25. Rabbi Elazar son of Rabbi Shimon counts one step of monetary causation, and Abaye reports agreement on direct and doubly indirect cases.
MODEL: Encode whether an outcome is compatible with the account, not simply whether the witness is liable. The middle case in Abaye’s consensus constraints leaves room for either view.
-/
namespace Talmud.WitnessCausalDepth
open Catalog

def test (v : Person) (z : Prop) (d : Nat) := d≤2 ∧ (v=«rabbi-elazar-b-shimon» ∧ (z ↔ d≤1) ∨ v=«abaye» ∧ (d=0 → z) ∧ (d=2 → ¬z))

theorem criterion (d : Nat) :
    test «abaye» True d ∧ test «abaye» False d ↔ d=1 := by
  simp [test,«rabbi-elazar-b-shimon»,«abaye»] at * <;> grind

theorem boundary (z : Prop) (d : Nat) (q : test «abaye» z d) :
    ¬test «rabbi-elazar-b-shimon» z d ↔ d=1 ∧ ¬z := by
  simp [test,«rabbi-elazar-b-shimon»,«abaye»] at * <;> grind

end Talmud.WitnessCausalDepth
