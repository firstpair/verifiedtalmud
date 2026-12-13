import VerifiedTalmud.Catalog

namespace Talmud.OpposedCities
open Catalog
set_option autoImplicit false

def cities (p : Person) (c j : Prop) := p=«rav-nahman-b-yitzhak» ∧ (¬(c ∧ j) ∧ ¬(¬c ∧ ¬j))

theorem opposite (c j : Prop) (h : cities «rav-nahman-b-yitzhak» c j) : (c ↔ ¬j) ∧ (j ↔ ¬c) := by
  unfold cities at *
  grind

theorem switch (c j u v : Prop) (x : cities «rav-nahman-b-yitzhak» c j) (y : cities «rav-nahman-b-yitzhak» u v) : (c ↔ u) ↔ (j ↔ v) := by
  unfold cities at *
  grind

end Talmud.OpposedCities
