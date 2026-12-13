import VerifiedTalmud.Catalog

namespace Talmud.FigConnection
open Catalog

/- SOURCE: Chullin 128b:2–3.
MODELING: Pappa’s question leaves the handle relation unresolved. Compare Judah’s purity rule for a branch attached by bark with the additional survival test. -/

def figConnection (p : Person) (bark : Prop) (survives : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (bark ∧ ¬(bark ∧ survives))

theorem criterion (bark : Prop) (survives : Prop) : figConnection «rabbi-yehudah-b-ilai» bark survives ↔ bark ∧ ¬survives := by
  unfold figConnection at *
  grind

theorem consequence (bark : Prop) (survives : Prop) (more : Prop) : figConnection «rabbi-yehudah-b-ilai» bark survives ∧ ¬figConnection «rabbi-yehudah-b-ilai» bark (survives ∨ more) ↔ figConnection «rabbi-yehudah-b-ilai» bark survives ∧ more := by
  unfold figConnection at *
  grind

end Talmud.FigConnection
