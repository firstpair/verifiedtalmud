import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 53b:10-11. Rav Sheshet proposes refusal as the case distinguishing Rabbi Yehuda’s maintenance rule.
MODEL: Compare those at the father’s house, distinguishing uninterrupted presence from return after refusal.
-/
namespace Talmud.SupportRefusal
open Catalog

def test (v : Person) (home refused : Prop) := home ∧ (v=«rav-sheshet» ∨ ¬refused)

theorem gap (h r : Prop) :
    (test «rav-sheshet» h r ∧ ¬test «rabbi-yehudah-b-ilai» h r) ↔ h ∧ r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-sheshet»] at * <;> grind

theorem common (h r : Prop) :
    (test «rabbi-yehudah-b-ilai» h r ∧ test «rav-sheshet» h r) ↔ h ∧ ¬r := by
  simp [test,«rabbi-yehudah-b-ilai»,«rav-sheshet»] at * <;> grind

end Talmud.SupportRefusal
