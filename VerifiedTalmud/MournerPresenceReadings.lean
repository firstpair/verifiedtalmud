import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 18a:3. Rav Pappa confines the exemption to the turning-away case. Rav Ashi treats burial responsibility as presence.
MODEL: Vary burial responsibility and physical presence as independent conditions to test the stated ground of exemption.
-/
namespace Talmud.MournerPresenceReadings
open Catalog

def test (v : Person) (r p : Prop) := v=«rav-pappa» ∧ r ∧ p ∨ v=«rav-ashi» ∧ r

theorem criterion (r p : Prop) :
    test «rav-ashi» r p ∧ ¬test «rav-pappa» r p ↔ r ∧ ¬p := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

theorem boundary (r p : Prop) :
    (test «rav-pappa» r p ↔ test «rav-ashi» r p) ∧ (test «rav-pappa» r (¬p) ↔ test «rav-ashi» r (¬p)) ↔ ¬r := by
  simp [test,«rav-pappa»,«rav-ashi»] at * <;> grind

end Talmud.MournerPresenceReadings
