import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 43a:17. Rabbi Natan reports one versus two additional witnesses with an agent. The subsequent reversal swaps schools.
MODEL: Model the two minima without fixing which school owns each, assuming an agent can contribute at most one testimony.
-/
namespace Talmud.AgentWitnessDeficit
open Catalog

def test (v : Person) (c : Prop) (n : Nat) := v=«rabbi-natan-habavli» ∧ (2≤n ∨ c ∧ 1≤n)

theorem criterion (n : Nat) :
    test «rabbi-natan-habavli» True n ∧ ¬test «rabbi-natan-habavli» False n ↔ n=1 := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) :
    test «rabbi-natan-habavli» True n ↔ test «rabbi-natan-habavli» False (n+1) := by
  simp [test] at * <;> grind

end Talmud.AgentWitnessDeficit
