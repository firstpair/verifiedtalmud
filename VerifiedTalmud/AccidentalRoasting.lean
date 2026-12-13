import VerifiedTalmud.Catalog

namespace Talmud.AccidentalRoasting
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:8:10.
MODELING: Abbahu explains the locust prohibition by mixture. Test the evidentiary value of prohibition alone for accidental cooking under these two possible grounds. -/

def explained (p : Person) (mixture : Prop) := p=«rabbi-abahu» ∧ mixture

def forbidden (cooking : Prop) (mixture : Prop) := cooking ∨ mixture

theorem defeatedInference (cooking : Prop) (mixture : Prop) : forbidden cooking mixture ∧ ¬cooking ↔ explained «rabbi-abahu» mixture ∧ ¬cooking := by
  unfold explained forbidden at *
  grind

theorem groundNotExcluded (mixture : Prop) : explained «rabbi-abahu» mixture → forbidden True mixture ∧ forbidden False mixture := by
  unfold explained forbidden at *
  grind

end Talmud.AccidentalRoasting
