import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 17a:2. One reading adds David to the three patriarchs and another takes his verse as an expression of distress.
MODEL: Treat the reading of the psalm as the only disputed warrant. On the distress reading he is absent from this list, without a conclusion about his actual spiritual state.
-/
namespace Talmud.DavidPsalmAlternative
open Catalog

def test (v : Person) (d : Prop) (n : Nat) := v=«king-david» ∧ ((d ∧ n=3) ∨ (¬d ∧ n=4))

theorem criterion (d : Prop) (n : Nat) (h : test «king-david» d n) :
    (3<n ↔ ¬d) ∧ (n≤3 ↔ d) := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) (n m : Nat) (h : test «king-david» d n) (q : test «king-david» (¬d) m) :
    n+m=7 ∧ n≠m := by
  simp [test] at * <;> grind

end Talmud.DavidPsalmAlternative
