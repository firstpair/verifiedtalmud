import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 4b:5-9. Rabbi excludes notes alone. The Sages require legal movability and intrinsic monetary value.
MODEL: Use the listed classes at sufficient value. Treat a security lacking intrinsic value as a note and land equivalents as immovable.
-/
namespace Talmud.RedemptionTypes
open Catalog

def test (v : Person) (movable intrinsic : Prop) := intrinsic ∧ (v=«rabi» ∨ movable)

theorem difference (m i : Prop) :
    (test «rabi» m i ∧ ¬(m ∧ i)) ↔ i ∧ ¬m := by
  simp [test] at * <;> grind

theorem stable (m i : Prop) (h : m) :
    (test «rabi» m i ↔ m ∧ i) ∧ ¬test «rabi» m False := by
  simp [test] at * <;> grind

end Talmud.RedemptionTypes
