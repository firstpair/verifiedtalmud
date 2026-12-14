import VerifiedTalmud.Catalog

namespace Talmud.ScentedTitheLiquids
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 2:1:11.
MODELING: Treat normal use as decisive for the two perfumed second tithe liquids. Test what the opposed rulings imply. -/

def custom (wineNormal : Prop) (oilNormal : Prop) (wine : Prop) (oil : Prop) := (wine ↔ wineNormal) ∧ (oil ↔ oilNormal)

def rulings (wine : Prop) (oil : Prop) := ¬wine ∧ oil

theorem asymmetry (wineNormal : Prop) (oilNormal : Prop) (wine : Prop) (oil : Prop) : custom wineNormal oilNormal wine oil → (rulings wine oil ↔ ¬wineNormal ∧ oilNormal) := by
  unfold custom rulings at *
  grind

theorem scentAloneFails (wine : Prop) (oil : Prop) : rulings wine oil → ¬∃ common : Prop, (wine ↔ common) ∧ (oil ↔ common) := by
  unfold rulings at *
  grind

end Talmud.ScentedTitheLiquids
