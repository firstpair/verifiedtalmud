import VerifiedTalmud.Catalog

namespace Talmud.GrapesInstruction
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:8:6.
MODELING: Compare Simeon’s instruction with the intervention distinguishing purchase from the person’s own act. Leave the intervening speaker unresolved. -/

def lesson (p : Person) (aware : Prop) := p=«simeon-b-hiyya» ∧ aware

def distinction (purchase : Prop) (aware : Prop) := ¬purchase ∨ aware

theorem reach (purchase : Prop) (aware : Prop) : distinction purchase aware ∧ ¬lesson «simeon-b-hiyya» aware ↔ ¬purchase ∧ ¬aware := by
  unfold lesson distinction at *
  grind

theorem knowledgeDiagnostic (aware : Prop) : (distinction False aware ↔ lesson «simeon-b-hiyya» aware) ↔ aware := by
  unfold lesson distinction at *
  grind

end Talmud.GrapesInstruction
