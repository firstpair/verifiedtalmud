import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 9:1:9. Rav extends appearance bans even to private rooms. The baraita on visible trim and cushions challenges that extension.
MODEL: Model transfer conditional on classification as the same appearance case.
-/
namespace Talmud.PrivateAppearanceObjection
open Catalog

def test (v : Person) (a i b : Prop) := v=«rav» ∧ (a ∧ i → b)

theorem criterion (a i b : Prop) (h : test «rav» a i b) (q : a ∧ ¬b) :
    ¬i := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    test «rav» a i True ∧ ¬test «rav» a i False ↔ a ∧ i := by
  simp [test] at * <;> grind

end Talmud.PrivateAppearanceObjection
