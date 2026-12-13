import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 7:6:4. Rabbi Yoḥanan’s reported courtyard rule is qualified by actual public passage in courts and alleys.
MODEL: Compare the location label alone with the traffic qualification for the covering mentioned.
-/
namespace Talmud.PassingPublic
open Catalog

def test (v : Person) (court publicTraffic corrected : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (corrected ∧ ¬publicTraffic ∨ ¬corrected ∧ court)

theorem criterion (c p : Prop) :
    (test «rabbi-yochanan-b-napacha» c p False ↔ test «rabbi-yochanan-b-napacha» c p True) ↔ (c ↔ ¬p) := by
  simp [test] at * <;> grind

theorem boundary (c p : Prop) :
    test «rabbi-yochanan-b-napacha» c p True ↔ test «rabbi-yochanan-b-napacha» (¬c) p True := by
  simp [test] at * <;> grind

end Talmud.PassingPublic
