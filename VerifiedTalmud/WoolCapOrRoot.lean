import VerifiedTalmud.Catalog

namespace Talmud.WoolCapOrRoot
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:4.
MODELING: Contrast Yehuda's wool cap reading with the root reading. Assume mutually exclusive referents and test the inference about amulets only if the root is identified as an amulet. -/

def cap (p : Person) (wool : Prop) (root : Prop) := p=«rav-yehudah-b-yechezkel» ∧ wool ∧ ¬root

def alternative (wool : Prop) (root : Prop) := root ∧ ¬wool

def basis (root : Prop) (amulet : Prop) := root ∧ amulet

theorem noInferenceOnCapReading (wool : Prop) (root : Prop) (amulet : Prop) : cap «rav-yehudah-b-yechezkel» wool root → ¬basis root amulet ∧ ¬alternative wool root := by
  unfold cap alternative basis at *
  grind

theorem extraClassificationNeeded (wool : Prop) (root : Prop) (amulet : Prop) : cap «rav-yehudah-b-yechezkel» wool root ∨ alternative wool root → (basis root amulet ↔ alternative wool root ∧ amulet) := by
  unfold cap alternative basis at *
  grind

end Talmud.WoolCapOrRoot
