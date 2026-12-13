import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 61a:3-4. Rava contrasts four required shavings with the three sufficient if removal alone were the objective.
MODEL: Use the two proposed totals as exact minima. A schedule sufficient for either is weaker evidence than an express requirement.
-/
namespace Talmud.FourthAct
open Catalog

def test (v : Person) (separate : Bool) (performed : Nat) := v=«rava» ∧ (if separate then 4 else 3)≤performed

theorem diagnosis (n : Nat) :
    test «rava» false n ∧ ¬test «rava» true n ↔ n=3 := by
  simp [test] at * <;> omega

theorem required (s : Bool) :
    test «rava» s 4 ∧ ¬test «rava» s 3 ↔ s=true := by
  simp [test] at * <;> grind

end Talmud.FourthAct
