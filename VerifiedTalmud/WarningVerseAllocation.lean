import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 46a:6-8. Rabbi Elazar and Rabbi Natan derive the warning from different verses and reserve the other for separate uses.
MODEL: Track the availability of the talebearing and evil speech texts for the warning after exclusive reservations.
-/
namespace Talmud.WarningVerseAllocation
open Catalog

def test (v : Person) (t e : Prop) := v=«rabbi-elazar-b-pedat» ∧ t ∨ v=«rabbi-natan-habavli» ∧ e

theorem criterion (t e : Prop) :
    (test «rabbi-elazar-b-pedat» t e ∨ test «rabbi-natan-habavli» t e) ∧ ¬(test «rabbi-elazar-b-pedat» t e ∧ test «rabbi-natan-habavli» t e) ↔ (t ↔ ¬e) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-natan-habavli»] at * <;> grind

theorem boundary (t e : Prop) (q : test «rabbi-elazar-b-pedat» t e) :
    test «rabbi-natan-habavli» e t ∧ (test «rabbi-elazar-b-pedat» e t ↔ test «rabbi-natan-habavli» t e) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-natan-habavli»] at * <;> grind

end Talmud.WarningVerseAllocation
