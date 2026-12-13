import VerifiedTalmud.Catalog

namespace Talmud.MedicinalWaters
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:8:3.
MODELING: Compare Jonah’s exception with the all-water response. Keep Abun’s alternative formula separate. -/

def jonah (p : Person) (thirsty : Prop) (medicinal : Prop) := p=«rabbi-yonah» ∧ thirsty ∧ ¬medicinal

def general (thirsty : Prop) := thirsty

def alternative (p : Person) (medicinal : Prop) := p=«rabbi-abun-jerusalem» ∧ medicinal

theorem recoveredBranch (thirsty : Prop) (medicinal : Prop) : general thirsty → (alternative «rabbi-abun-jerusalem» medicinal ↔ ¬jonah «rabbi-yonah» thirsty medicinal) := by
  unfold jonah general alternative at *
  grind

theorem nonoverlap (thirsty : Prop) (medicinal : Prop) : ¬(jonah «rabbi-yonah» thirsty medicinal ↔ alternative «rabbi-abun-jerusalem» medicinal) ↔ thirsty ∨ medicinal := by
  unfold jonah alternative at *
  grind

end Talmud.MedicinalWaters
