import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 131a:7-9. Rav Pappa distinguishes a future asset from a future recipient even under Rabbi Meir, then invokes a court stipulation.
MODEL: Compare only these barriers and the stated exception, not all requirements of transfer.
-/
namespace Talmud.UnbornRecipient
open Catalog

def test (v : Person) (court asset recipient : Prop) := court ∨ recipient ∧ (asset ∨ v=«rabbi-meir»)

theorem necessity (a r : Prop) :
    (test «rabbi-meir» True a r ∧ ¬test «rabbi-meir» False a r) ↔ ¬r := by
  simp [test] at * <;> grind

theorem identify (c r : Prop) :
    (test «rabbi-meir» c False r ↔ test «rabbi-meir» c True r) ∧ (¬test «rabbi-meir» c False r ↔ ¬c ∧ ¬r) := by
  simp [test] at * <;> grind

end Talmud.UnbornRecipient
