import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 120a:11. Rav and Rabbi Yoḥanan differ over the two additional requirements at a private altar.
MODEL: Test compliance with the two disputed conditions alone, leaving other criteria fixed.
-/
namespace Talmud.PrivateAltarScope
open Catalog

def test (v : Person) (first second : Prop) := v=«rav» ∨ (first ∧ second)

theorem gap (a b : Prop) :
    (test «rav» a b ∧ ¬test «rabbi-yochanan-b-napacha» a b) ↔ ¬a ∨ ¬b := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem repair (a b : Prop) :
    (¬test «rabbi-yochanan-b-napacha» a b ∧ (test «rabbi-yochanan-b-napacha» True b ∨ test «rabbi-yochanan-b-napacha» a True)) ↔ ¬(a ↔ b) := by
  simp [test,«rav»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.PrivateAltarScope
