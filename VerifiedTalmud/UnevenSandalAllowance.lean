import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 60b:6. Rabbi Natan gives seven and Rabbi allows thirteen for an uneven sandal.
MODEL: Model the numbers as inclusive upper bounds for each sandal in a pair, not a dispute about reinforcement.
-/
namespace Talmud.UnevenSandalAllowance
open Catalog

def test (v : Person) (a b : Nat) := v=«rabbi-natan-habavli» ∧ a≤7 ∧ b≤7 ∨ v=«rabi» ∧ a≤13 ∧ b≤13

theorem criterion (a b : Nat) (h : a+b=14) :
    test «rabbi-natan-habavli» a b ↔ a=b := by
  simp [test,«rabbi-natan-habavli»,«rabi»] at * <;> grind

theorem boundary (a b : Nat) (h : test «rabi» a b) :
    a+b≤26 ∧ (14<a+b → ¬test «rabbi-natan-habavli» a b) := by
  simp [test,«rabbi-natan-habavli»,«rabi»] at * <;> grind

end Talmud.UnevenSandalAllowance
