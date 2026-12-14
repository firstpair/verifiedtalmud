import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 30a:6-7. Rabbi prefers remaining seated even where someone can hold the mount.
MODEL: Compare the conditional dismount instruction with Rabbi’s composure-based practice. Do not resolve the attribution of the ruling.
-/
namespace Talmud.RiderAssistanceCondition
open Catalog

def test (v : Person) (a h r : Prop) := v=«rabi» ∧ ((r ↔ a ∨ ¬h))

theorem criterion (h r : Prop) :
    ¬(test «rabi» True h r ↔ test «rabi» False h r) ↔ h := by
  simp [test] at * <;> grind

theorem boundary (a r : Prop) :
    test «rabi» a False r ∧ test «rabi» a True r ↔ a ∧ r := by
  simp [test] at * <;> grind

end Talmud.RiderAssistanceCondition
