import VerifiedTalmud.Catalog

namespace Talmud.ResidualProhibition
open Catalog

/- SOURCE: Chullin 96a:10.
MODELING: Following Sheshet, distinguish the common Torah component from a separate remaining part. Core and residue indicate presence in the portion under consideration. -/

def meir (p : Person) (core : Prop) (residue : Prop) := p=«rabbi-meir» ∧ (core ∨ residue)

def judah (p : Person) (core : Prop) := p=«rabbi-yehudah-b-ilai» ∧ core

theorem onlyDisputedPart (core : Prop) (residue : Prop) : ¬(meir «rabbi-meir» core residue ↔ judah «rabbi-yehudah-b-ilai» core) ↔ residue ∧ ¬core := by
  unfold meir judah at *
  grind

theorem diagnosticValue (core : Prop) (residue : Prop) : (meir «rabbi-meir» core residue → ¬judah «rabbi-yehudah-b-ilai» core → residue) ∧ (meir «rabbi-meir» True True ∧ judah «rabbi-yehudah-b-ilai» True) := by
  unfold meir judah at *
  grind

end Talmud.ResidualProhibition
