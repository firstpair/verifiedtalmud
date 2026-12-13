import VerifiedTalmud.Catalog

namespace Talmud.SingularWoodPledge
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 9:5:4.
MODELING: Apply the suggested one-log obligation to singular pledges, two as the minimum for each plural one. The Yose bar Abun key identifies the transmitter of the singular question only. Counts refer to distinct pledges met by separate logs. -/

def sufficient (p : Person) (amount : Nat) (singles : Nat) (plurals : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ singles+2*plurals≤amount

theorem rewordingCost (amount : Nat) (singles : Nat) (plurals : Nat) : 0<singles → (sufficient «rebbi-yose-b-rebbu-abun» amount (singles-1) (plurals+1) ↔ singles+2*plurals+1≤amount) := by
  unfold sufficient at *
  grind

theorem maximumPluralCount (amount : Nat) (singles : Nat) (plurals : Nat) : sufficient «rebbi-yose-b-rebbu-abun» amount singles plurals → plurals≤amount-(singles+plurals) ∧ (plurals=amount-(singles+plurals) ↔ amount=singles+2*plurals) := by
  unfold sufficient at *
  grind

end Talmud.SingularWoodPledge
