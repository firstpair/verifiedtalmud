import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulAmphora
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 1:8:4–5.
MODELING: Eliezer calls for protection, Yehoshua for exposure and Gamliel for no change. Measure when the current state already fulfills each directional proposal. -/

def secure (p : Person) (hidden : Prop) (covered : Prop) := p=Person.eliezer ∧ hidden ∧ covered

def expose (p : Person) (hidden : Prop) (covered : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ ¬hidden ∧ ¬covered

theorem mixedState (hidden : Prop) (covered : Prop) : ¬secure Person.eliezer hidden covered ∧ ¬expose «rabbi-yehoshua-b-hananyah» hidden covered ↔ (hidden ↔ ¬covered) := by
  unfold secure expose at *
  grind

theorem opposingEndpoints (hidden : Prop) (covered : Prop) : secure Person.eliezer hidden covered ↔ expose «rabbi-yehoshua-b-hananyah» (¬hidden) (¬covered) := by
  unfold secure expose at *
  grind

end Talmud.DoubtfulAmphora
