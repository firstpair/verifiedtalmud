import VerifiedTalmud.Catalog

namespace Talmud.ContractMaintenance
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 15:3:4.
MODELING: Model Eleazar ben Azariah’s parallel as a shared necessary time condition, without equating the substantive eligibility requirements for support and inheritance. Time begins at the death event. -/

def claim (p : Person) (afterDeath eligible : Prop) :=
  p=«rabbi-elazar-b-azaryah» ∧ afterDeath ∧ eligible

theorem difference (d i s : Prop) : (¬(claim «rabbi-elazar-b-azaryah» d i ↔ claim «rabbi-elazar-b-azaryah» d s)) ↔ d ∧ ¬(i ↔ s) := by
  unfold claim at *
  grind

theorem time (d i s : Prop) (h : i ∨ s) : (¬claim «rabbi-elazar-b-azaryah» d i ∧ ¬claim «rabbi-elazar-b-azaryah» d s) ↔ ¬d := by
  unfold claim at *
  grind

end Talmud.ContractMaintenance
