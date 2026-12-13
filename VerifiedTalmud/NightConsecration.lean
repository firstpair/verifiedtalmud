import VerifiedTalmud.Catalog

/-!
SOURCE: Temurah 14a:22-23. Rava links night consecration to night presentation. Rabbi Yehoshua ben Levi’s report limits accompanying libations to day.
MODEL: Apply both premises to one accompanying offering. The conclusion is conditional on that identification.
-/
namespace Talmud.NightConsecration
open Catalog

def test (v : Person) (consecrate present : Prop) := (v=«rava» ∧ (consecrate → present)) ∨ (v=«rabbi-yehoshua-b-levi» ∧ ¬present)

theorem joint (c p : Prop) :
    (test «rava» c p ∧ test «rabbi-yehoshua-b-levi» c p) ↔ ¬c ∧ ¬p := by
  simp [test,«rava»,«rabbi-yehoshua-b-levi»] at * <;> grind

theorem independent :
    test «rava» True True ∧ test «rabbi-yehoshua-b-levi» True False := by
  simp [test,«rava»,«rabbi-yehoshua-b-levi»] at * <;> grind

end Talmud.NightConsecration
