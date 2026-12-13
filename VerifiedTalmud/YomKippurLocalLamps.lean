import VerifiedTalmud.Catalog

namespace Talmud.YomKippurLocalLamps
open Catalog

/- SOURCE: Pesachim 53b:10–11.
MODELING: Apply the Mishnah's custom to homes, with the listed communal and care settings as exceptions. Compare practices in light of Rava's report of a common objective. -/

def practice (custom : Prop) (exceptional : Prop) (lit : Prop) := (lit ↔ custom ∨ exceptional)

theorem sharedSetting (exceptional : Prop) (lit : Prop) : practice True exceptional lit ∧ practice False exceptional lit ↔ exceptional ∧ lit := by
  unfold practice at *
  grind

theorem recoveringCustom (custom : Prop) (exceptional : Prop) (lit : Prop) : ¬exceptional → practice custom exceptional lit → ∀ other, practice other exceptional lit → (other ↔ custom) := by
  unfold practice at *
  grind

end Talmud.YomKippurLocalLamps
