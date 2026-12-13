import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 37b:3. Rabbi Yoḥanan distinguishes leaving from returning on the specified stove.
MODEL: Fix the food and fuel described. Test the preparation condition alone.
-/
namespace Talmud.ReturnReadiness
open Catalog

def test (v : Person) (returned swept ash : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (returned → swept ∨ ash)

theorem difference (s a : Prop) :
    ¬(test «rabbi-yochanan-b-napacha» True s a ↔ test «rabbi-yochanan-b-napacha» False s a) ↔ ¬s ∧ ¬a := by
  simp [test] at * <;> grind

theorem redundancy (s a : Prop) :
    (test «rabbi-yochanan-b-napacha» True False a ∧ test «rabbi-yochanan-b-napacha» True s False) ↔ s ∧ a := by
  simp [test] at * <;> grind

end Talmud.ReturnReadiness
