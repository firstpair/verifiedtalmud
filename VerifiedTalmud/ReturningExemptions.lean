import VerifiedTalmud.Catalog

namespace Talmud.ReturningExemptions
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:10:6.
MODELING: Yose ben Abun reports Rav on four exemptions in each direction. Count applications separately from distinct exemptions, assuming one outward and one return passage. -/

def equalLegs (p : Person) (outgoing : Nat) (returning : Nat) (total : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ outgoing=returning ∧ total=outgoing+returning

theorem roundTrip (outgoing : Nat) (returning : Nat) (total : Nat) : equalLegs «rebbi-yose-b-rebbu-abun» outgoing returning total → outgoing=4 → total=8 := by
  unfold equalLegs at *
  grind

theorem recoverLegs (outgoing : Nat) (returning : Nat) : equalLegs «rebbi-yose-b-rebbu-abun» outgoing returning 8 ↔ outgoing=4 ∧ returning=4 := by
  unfold equalLegs at *
  grind

end Talmud.ReturningExemptions
