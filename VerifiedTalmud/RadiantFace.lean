import VerifiedTalmud.Catalog

namespace Talmud.RadiantFace
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:1:6.
MODELING: Compare the matron's proposed exhaustive list with Rabbi Yehuda bar Ilai's denial and alternative explanation. Wine denotes habitual drinking, not the festival cups. -/

def reply (p : Person) (wine : Prop) (interest : Prop) (swine : Prop) (study : Prop) (radiant : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬wine ∧ ¬interest ∧ ¬swine ∧ study ∧ (study → radiant)

def three (wine : Prop) (interest : Prop) (swine : Prop) (radiant : Prop) := radiant → wine ∨ interest ∨ swine

theorem counterexample (wine : Prop) (interest : Prop) (swine : Prop) (study : Prop) (radiant : Prop) : reply «rabbi-yehudah-b-ilai» wine interest swine study radiant → radiant ∧ ¬three wine interest swine radiant := by
  unfold reply three at *
  grind

theorem minimalEnlargement (extra : Prop) (wine interest swine study radiant : Prop) : reply «rabbi-yehudah-b-ilai» wine interest swine study radiant → ((radiant → wine ∨ interest ∨ swine ∨ extra) ↔ extra) := by
  unfold reply at *
  grind

end Talmud.RadiantFace
