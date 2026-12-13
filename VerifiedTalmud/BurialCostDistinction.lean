import VerifiedTalmud.Catalog

namespace Talmud.BurialCostDistinction
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 8:9:3.
MODELING: Distinguish the ordinary wife from the special inheritance situation. Burial records the responsibility under discussion, not whether burial takes place. -/

def resolution (ordinary : Prop) (ketubah : Prop) (burial : Prop) := (ordinary → burial) ∧ (¬ordinary → (burial ↔ ketubah))

theorem whereTheDistinctionMatters (ordinary : Prop) (ketubah : Prop) (burial : Prop) : resolution ordinary ketubah burial → ¬ketubah → (burial ↔ ordinary) := by
  unfold resolution at *
  grind

theorem noGeneralConverse (ordinary : Prop) (ketubah : Prop) (burial : Prop) : resolution ordinary ketubah burial → (¬burial ↔ ¬ordinary ∧ ¬ketubah) ∧ ((burial ∧ ¬ketubah) ↔ ordinary ∧ ¬ketubah) := by
  unfold resolution at *
  grind

end Talmud.BurialCostDistinction
