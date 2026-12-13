import VerifiedTalmud.Catalog

namespace Talmud.FourAppearances
open Catalog

/- SOURCE: Niddah 21a:9.
MODELING: For the isolated tissue case use Samuel’s four-type limitation on Judah. Compare an unrestricted reading. -/

def limited (p : Person) (listed : Prop) (impure : Prop) := p=«shmuel-(amora)» ∧ (impure ↔ listed)

def blanket (impure : Prop) := impure

theorem decisiveClassification (listed : Prop) (impure : Prop) : limited «shmuel-(amora)» listed impure → (¬blanket impure ↔ ¬listed) := by
  unfold limited blanket at *
  grind

theorem rivalOutcomes (listed : Prop) (impure : Prop) : ¬listed → (limited «shmuel-(amora)» listed impure ↔ ¬blanket impure) := by
  unfold limited blanket at *
  grind

end Talmud.FourAppearances
