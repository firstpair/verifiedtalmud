import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:10. Rabbi Yehuda requires the ship to touch ground but accepts the fixed perforated pot discussed in Rabbi Elazar’s report.
MODEL: Test the final contrast between a shifting ship and fixed pot above the ground. Compare the ground test for the ship with coverage of a stationary pot without direct contact.
-/
namespace Talmud.ShipGroundContact
open Catalog

def test (v : Person) (g s : Prop) := v=«rabbi-yehudah-b-ilai» ∧ g ∨ v=«rabbi-elazar-b-pedat» ∧ (g ∨ s)

theorem criterion (g s : Prop) :
    test «rabbi-elazar-b-pedat» g s ∧ ¬test «rabbi-yehudah-b-ilai» g s ↔ ¬g ∧ s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (g s : Prop) :
    test «rabbi-elazar-b-pedat» g s ∧ test «rabbi-elazar-b-pedat» g (¬s) ↔ test «rabbi-yehudah-b-ilai» g s := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.ShipGroundContact
