import VerifiedTalmud.Catalog

namespace Talmud.ShiftedOath
open Catalog

/- SOURCE: Bava Metzia 112b:3–5.
MODELING: Shmuel describes transfer of the oath in the wage dispute. Compare the parties’ available oaths as alternative procedural conditions. -/

def shiftedOath (p : Person) (shifted : Prop) (worker : Prop) (employer : Prop) := p=«shmuel-(amora)» ∧ ((shifted ∧ worker) ∨ (¬shifted ∧ employer))

theorem criterion (worker : Prop) (employer : Prop) : shiftedOath «shmuel-(amora)» True worker employer ∧ ¬shiftedOath «shmuel-(amora)» False worker employer ↔ worker ∧ ¬employer := by
  unfold shiftedOath at *
  grind

theorem consequence (worker : Prop) (employer : Prop) : (shiftedOath «shmuel-(amora)» True worker employer ↔ shiftedOath «shmuel-(amora)» False worker employer) ↔ (worker ↔ employer) := by
  unfold shiftedOath at *
  grind

end Talmud.ShiftedOath
