import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 50a:17-19. Rabbi Shimon’s ranking is defended by appeal to the special rule for the betrothed priest’s daughter.
MODEL: Treat a special reassignment as aggravating, the crucial premise in the argument. Ranks are ordinal with larger numbers more severe.
-/
namespace Talmud.PriestlyRankArgument
open Catalog

def test (v : Person) (ordinary special : Nat) (aggravating : Prop) := v=«shimon-bar-yochai» ∧ ordinary≠special ∧ (aggravating → ordinary≤special)

theorem criterion (o s : Nat) (h : test «shimon-bar-yochai» o s True) :
    s≥o+1 ∧ ¬test «shimon-bar-yochai» s o True := by
  simp [test] at * <;> grind

theorem boundary (o s : Nat) :
    test «shimon-bar-yochai» o s False ∧ ¬test «shimon-bar-yochai» o s True ↔ s<o := by
  simp [test] at * <;> grind

end Talmud.PriestlyRankArgument
