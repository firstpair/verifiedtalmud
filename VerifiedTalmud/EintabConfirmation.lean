import VerifiedTalmud.Catalog

namespace Talmud.EintabConfirmation
open Catalog

/- SOURCE: Rosh Hashanah 25a:9.
MODELING: Treat Rabbi's instruction to Hiyya to send the David message as a protocol. Assume faithful confirmations only and distinguish a morning observation from an actual decision. -/

def faithful (p : Person) (sanctified : Prop) (signal : Prop) := p=rabi ∧ (signal → sanctified)

def complete (p : Person) (sanctified : Prop) (signal : Prop) := p=«rabbi-chiyya» ∧ (sanctified → signal)

theorem missingMessage (sanctified : Prop) (signal : Prop) : ¬signal → (complete «rabbi-chiyya» sanctified signal ↔ ¬sanctified) ∧ faithful rabi True signal ∧ faithful rabi False signal := by
  unfold faithful complete at *
  grind

theorem roleOfConfirmation (sanctified : Prop) (signal : Prop) : faithful rabi sanctified signal → complete «rabbi-chiyya» sanctified signal → ¬(signal ↔ ¬sanctified) := by
  unfold faithful complete at *
  grind

end Talmud.EintabConfirmation
