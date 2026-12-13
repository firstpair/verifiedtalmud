import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:7:5. Rabbi Yehoshua ben Levi explains another student’s conduct by Rabbi Simai’s view on preparation.
MODEL: Compare that exception for gentile supplies with a general advance-readiness test. No inference that the student who declined stated a universal prohibition.
-/
namespace Talmud.PlumPreparationException
open Catalog

def test (v w : Person) (r g p : Prop) := v=«rebbi-simai» ∧ w=«rabbi-yehoshua-b-levi» ∧ (p ∨ r ∧ g)

theorem criterion (g p : Prop) :
    test «rebbi-simai» «rabbi-yehoshua-b-levi» True g p ∧ ¬test «rebbi-simai» «rabbi-yehoshua-b-levi» False g p ↔ g ∧ ¬p := by
  simp [test,«rebbi-simai»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem boundary (r g : Prop) :
    test «rebbi-simai» «rabbi-yehoshua-b-levi» r g True ∧ ¬test «rebbi-simai» «rabbi-yehoshua-b-levi» r g False ↔ ¬r ∨ ¬g := by
  simp [test,«rebbi-simai»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.PlumPreparationException
