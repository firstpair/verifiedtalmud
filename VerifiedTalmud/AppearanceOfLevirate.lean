import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 11:2:3. Rabbi Yoḥanan’s prohibition is tested against a proposed childless exception and the danger of apparent levirate among converts.
MODEL: Use the limiting condition of recognition after conversion and compare the narrow proposal with the wider appearance rationale.
-/
namespace Talmud.AppearanceOfLevirate
open Catalog

def test (v : Person) (r c w : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (r ∧ (c ∨ w))

theorem criterion (r c : Prop) :
    test «rabbi-yochanan-b-napacha» r c True ∧ ¬test «rabbi-yochanan-b-napacha» r c False ↔ r ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (c w : Prop) :
    test «rabbi-yochanan-b-napacha» True c w ∧ ¬test «rabbi-yochanan-b-napacha» False c w ↔ c ∨ w := by
  simp [test] at * <;> grind

end Talmud.AppearanceOfLevirate
