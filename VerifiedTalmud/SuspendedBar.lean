import VerifiedTalmud.Catalog

namespace Talmud.SuspendedBar
open Catalog

/- SOURCE: Yevamot 32a:10–11.
MODELING: For Ashi’s answer, prior means the first bar remains operative and pending means the second is poised to take effect when the first lapses. Consider these bars only. -/

def activation (p : Person) (prior : Prop) (pending : Prop) (active : Prop) := p=«rav-ashi» ∧ (active ↔ pending ∧ ¬prior)

def free (prior : Prop) (active : Prop) := ¬prior ∧ ¬active

theorem noPermissiveInterval (prior : Prop) (pending : Prop) (active : Prop) : activation «rav-ashi» prior pending active → pending → ¬free prior active ∧ ¬(prior ∧ active) := by
  unfold activation free at *
  grind

theorem unobservableSuspension (prior : Prop) : prior → activation «rav-ashi» prior True False ∧ activation «rav-ashi» prior False False := by
  unfold activation at *
  grind

end Talmud.SuspendedBar
