import VerifiedTalmud.Catalog

namespace Talmud.LodEulogy
open Catalog

/- SOURCE: Chagigah 18a:10–11.
MODELING: Use the passage’s correction of the Lod date and compare only the two stated weeks. Saturday indicates a festival falling on the Sabbath, not the day of eulogy. -/

def lod (p : Person) (assembled : Prop) (permitted : Prop) := p=«rabbi-tarfon» ∧ assembled ∧ ¬permitted

def calendar (festival : Prop) (assembled : Prop) (saturday : Prop) (permitted : Prop) := (festival → ¬assembled) ∧ (¬festival → (permitted ↔ saturday))

theorem recoveringTheDay (festival : Prop) (assembled : Prop) (saturday : Prop) (permitted : Prop) : lod «rabbi-tarfon» assembled permitted → calendar festival assembled saturday permitted → ¬festival ∧ ¬saturday := by
  unfold lod calendar at *
  grind

theorem whatAssemblyProves (festival : Prop) (assembled : Prop) : assembled → (calendar festival assembled False False ∧ calendar festival assembled True True ↔ ¬festival) := by
  unfold calendar at *
  grind

end Talmud.LodEulogy
