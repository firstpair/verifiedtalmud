import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 8:3:3. Rav cites the shared rope and Rabbi Yoḥanan cites carrying each other’s resistance. Both exempt the hair case.
MODEL: Compare stated grounds with the explicit common exception, without assuming any unreported arrangement exists.
-/
namespace Talmud.RopeOrDrag
open Catalog

def test (v : Person) (h r d : Prop) := ¬h ∧ ((v=«rav» ∧ r) ∨ (v=«rabbi-yochanan-b-napacha» ∧ d))

theorem criterion (h r d : Prop) :
    test «rav» h r d ∧ ¬test «rabbi-yochanan-b-napacha» h r d ↔ ¬h ∧ r ∧ ¬d := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (h r d : Prop) :
    (test «rav» h r d ↔ test «rabbi-yochanan-b-napacha» h r d) ↔ h ∨ (r ↔ d) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.RopeOrDrag
