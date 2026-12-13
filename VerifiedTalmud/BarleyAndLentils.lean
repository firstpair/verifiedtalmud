import VerifiedTalmud.Catalog

namespace Talmud.BarleyAndLentils
open Catalog

/- SOURCE: Nazir 9b:4–7.
MODELING: Compare the argument extending the fig analogy to lentils and the limitation to barley. Correction is the explicit reformulation in Rabbi Yohanan's explanation of the barley case. -/

def analogy (barley : Prop) (lentils : Prop) := barley → lentils

def limit (barley : Prop) (lentils : Prop) := barley ∧ ¬lentils

def explanation (p : Person) (barley : Prop) (correction : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (correction → barley)

theorem objectionToLimitation (barley : Prop) (lentils : Prop) : ¬analogy barley lentils ↔ limit barley lentils := by
  unfold analogy limit at *
  grind

theorem independentRoute (barley : Prop) (lentils : Prop) (correction : Prop) : explanation «rabbi-yochanan-b-napacha» barley correction → correction → (analogy barley lentils ↔ lentils) ∧ (limit barley lentils ↔ ¬lentils) := by
  unfold analogy limit explanation at *
  grind

end Talmud.BarleyAndLentils
